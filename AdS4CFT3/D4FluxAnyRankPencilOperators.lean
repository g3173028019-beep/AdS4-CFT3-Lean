import AdS4CFT3.D4FluxAnyRankDiagonalWeights
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-! # The genuine polarized determinant operators at arbitrary color rank

Pⱼ(A,B) is extracted from the determininant of the matrix pencil
tA+B at t^(n−j), not postulated as a formal generator. All n+1
functions are regular microscopic operators carrying exactly one
relative determinant charge. On A=1 and diagonal B Vieta's formula
identifies them with the elementary symmetric polynomials, a bridge
needed for proving their algebraic independence. -/
noncomputable section
namespace AdS4CFT3.D4FluxAnyRankPencilOperators
open Matrix Complex
open ABJM (ColorMatrix)
open D4FluxTwoFlavorColorLaw (P val law inputs)
open D4FluxGNOStackBifundamental (character)
abbrev Coords (n:ℕ):=MvPolynomial (Fin (n+1)) ℂ
def pm {n:ℕ} {R:Type} [CommRing R] (A B:Matrix (Fin n) (Fin n) R):Matrix (Fin n) (Fin n) (Polynomial R):=
  fun i j=>Polynomial.X*Polynomial.C (A i j)+Polynomial.C (B i j)
def pencil {n:ℕ} {R:Type} [CommRing R] (A B:Matrix (Fin n) (Fin n) R):Polynomial R:=(pm A B).det
theorem eval_pencil {n:ℕ} (A B:ColorMatrix n) (z:ℂ):(pencil A B).eval z=(z•A+B).det := by
  change Polynomial.evalRingHom z (pm A B).det=_;rw [RingHom.map_det]
  congr 1;ext i j;simp [pm,RingHom.mapMatrix_apply,Matrix.map_apply];ring
theorem map_pencil {n:ℕ} {R S:Type} [CommRing R] [CommRing S] (φ:R→+*S) (A B:Matrix (Fin n) (Fin n) R):
    (pencil A B).map φ=pencil (A.map φ) (B.map φ) := by
  change Polynomial.mapRingHom φ (pm A B).det=_
  rw [RingHom.map_det];unfold pencil;congr 1;ext i j;simp [pm,RingHom.mapMatrix_apply,Matrix.map_apply]
def coefficients {n:ℕ} (A B:ColorMatrix n) (j:Fin (n+1)):ℂ:=(pencil A B).coeff (n-j.val)
theorem covariant {n:ℕ} (L R A B:ColorMatrix n) (j:Fin (n+1)):
    coefficients (L*A*R) (L*B*R) j=L.det*R.det*coefficients A B j := by
  have E:pencil (L*A*R) (L*B*R)=Polynomial.C (L.det*R.det)*pencil A B:=by
    apply Polynomial.funext;intro z
    rw [eval_pencil,Polynomial.eval_mul,Polynomial.eval_C,eval_pencil]
    rw [show z•(L*A*R)+L*B*R=L*(z•A+B)*R by simp [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]]
    rw [Matrix.det_mul,Matrix.det_mul];ring
  unfold coefficients;rw [E,Polynomial.coeff_C_mul]
def generic (n:ℕ) (b:Bool):Matrix (Fin n) (Fin n) (P n):=fun i j=>MvPolynomial.X (b,i,j)
def generator (n:ℕ) (j:Fin (n+1)):P n:=(pencil (generic n false) (generic n true)).coeff (n-j.val)
theorem microscopic {n:ℕ} (j:Fin (n+1)) (A B:ColorMatrix n):val (generator n j) A B=coefficients A B j := by
  let φ:=MvPolynomial.eval (inputs A B)
  have l:(generic n false).map φ=A:=by ext i k;simp [Matrix.map_apply,generic,φ,inputs]
  have r:(generic n true).map φ=B:=by ext i k;simp [Matrix.map_apply,generic,φ,inputs]
  have E:=map_pencil φ (generic n false) (generic n true)
  rw [l,r] at E
  exact (Polynomial.coeff_map _ _).symm.trans (congrArg (fun T:Polynomial ℂ=>T.coeff (n-j.val)) E)
theorem singly_charged {n:ℕ} (j:Fin (n+1)):law 1 (generator n j) := by
  intro U V A B
  simp only [microscopic,ABJM.bifundamental,covariant,pow_one,character,Matrix.star_eq_conjTranspose,
    Matrix.det_conjTranspose,Complex.star_def]
def lift (n:ℕ):Coords n→ₐ[ℂ]P n:=MvPolynomial.aeval (generator n)
theorem lift_eval {n:ℕ} (Q:Coords n) (A B:ColorMatrix n):
    val (lift n Q) A B=MvPolynomial.eval (coefficients A B) Q := by
  change MvPolynomial.eval (inputs A B) (MvPolynomial.eval₂Hom MvPolynomial.C (generator n) Q)=_
  rw [MvPolynomial.map_eval₂Hom];congr 2
  · ext;simp
  · funext j;exact microscopic j A B
theorem homogeneous_law {n p:ℕ} (Q:Coords n) (q:Q.IsHomogeneous p):law p (lift n Q) := by
  intro U V A B;rw [lift_eval,lift_eval]
  have eq:coefficients (ABJM.bifundamental (U,V) A) (ABJM.bifundamental (U,V) B)=
      fun j=>character U V*coefficients A B j:=by
    funext j;simpa [microscopic] using singly_charged j U V A B
  rw [eq];exact q.eval_smul _ _
theorem diagonal_pencil {n:ℕ} (v:Fin n→ℂ):
    pencil 1 (Matrix.diagonal v)=∏i:Fin n,(Polynomial.X+Polynomial.C (v i)) := by
  have M:pm 1 (diagonal v)=diagonal (fun i=>Polynomial.X+Polynomial.C (v i)):=by
    ext i j;by_cases h:i=j <;>simp [pm,h,Matrix.diagonal_apply,Matrix.one_apply]
  rw [pencil,M,Matrix.det_diagonal]
theorem elementary {n:ℕ} (v:Fin n→ℂ) (j:Fin (n+1)):
    coefficients 1 (diagonal v) j=MvPolynomial.eval v (MvPolynomial.esymm (Fin n) ℂ j.val) := by
  have h:j.val≤n:=by omega
  rw [coefficients,diagonal_pencil,Finset.prod_X_add_C_coeff Finset.univ v (by simp)]
  simp [MvPolynomial.esymm,Nat.sub_sub_self h]
end AdS4CFT3.D4FluxAnyRankPencilOperators
#print axioms AdS4CFT3.D4FluxAnyRankPencilOperators.elementary
#print axioms AdS4CFT3.D4FluxAnyRankPencilOperators.homogeneous_law
