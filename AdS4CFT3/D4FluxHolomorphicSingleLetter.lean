import AdS4CFT3.D4FluxStackDeterminantDressing
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Holomorphic one-letter monopole covariants of a finite-rank flux stack

The weight test for a product of determinant dressings is not a
completeness proof. Here the dressing starts as an *arbitrary polynomial*
in all entries of one bifundamental complex matrix, with no assumed
invariance beyond the compact two-node gauge transformation law. For
nonnegative determinant weight its value is forced everywhere by its
value at the identity. The proof uses true biunitary diagonalization,
followed by polynomial uniqueness on a product of infinitely many phases.
It does not assume that a generic matrix is diagonalizable by similarity.
The rank may be zero for the positive statement. -/
noncomputable section
namespace AdS4CFT3.D4FluxHolomorphicSingleLetter
open Matrix Complex
open ABJM (ColorMatrix UN bifundamental phaseUnitary)
open D4FluxGNOStackBifundamental (character char_ne)
abbrev Entry (n:ℕ):=Fin n × Fin n
abbrev Poly (n:ℕ):=MvPolynomial (Entry n) ℂ
def value {n:ℕ} (F:Poly n) (A:ColorMatrix n):ℂ:=MvPolynomial.eval (fun ij=>A ij.1 ij.2) F
def onDiag {n:ℕ} (F:Poly n):MvPolynomial (Fin n) ℂ:=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun ij:Entry n=>if ij.1=ij.2 then MvPolynomial.X ij.1 else 0) F
theorem restrict_diag {n:ℕ} (F:Poly n) (x:Fin n→ℂ):
    MvPolynomial.eval x (onDiag F)=value F (Matrix.diagonal x) := by
  unfold onDiag value
  rw [MvPolynomial.map_eval₂Hom]
  congr 2
  · ext z;simp
  · funext ij
    by_cases h:ij.1=ij.2 <;> simp [h,Matrix.diagonal_apply]
def torus:Set ℂ:=Set.range (fun z:Circle=>(z:ℂ))
theorem torus_infinite:torus.Infinite := by
  have h:=Set.Icc_infinite Real.pi_pos
  have i:=Circle.exp_injOn_Icc (a:=0) (b:=Real.pi) (by linarith [Real.pi_pos])
  have u:=h.image i
  have co:Function.Injective (fun z:Circle=>(z:ℂ)):=fun _ _ eq=>Subtype.ext eq
  exact (u.image co.injOn).mono (Set.image_subset_range _ _)
/-- Testing a polynomial on independent unitary eigenphases separates it. -/
theorem phase_ext {ι:Type*} {p q:MvPolynomial ι ℂ}
    (h:∀z:ι→Circle,MvPolynomial.eval (fun i=>(z i:ℂ)) p=MvPolynomial.eval (fun i=>(z i:ℂ)) q):p=q := by
  apply MvPolynomial.funext_set (fun _=>torus) (fun _=>torus_infinite)
  intro x hx
  choose z hz using fun i=>hx i (Set.mem_univ i)
  simpa only [funext hz] using h z
/-- A single matrix admits an actual pair of unitary frames; this is a
    specialization of the established full scalar normal form. -/
theorem biunitary {n:ℕ} (A:ColorMatrix n):
    ∃ (g:UN n×UN n) (v:Fin n→ℂ), A=bifundamental g (Matrix.diagonal v) := by
  let Y:Fin 4→ColorMatrix n:=fun _=>A
  have vac:ABJM.normalizedPotential Y=0:=(ABJM.potential_zero_iff_triples _).2
    (fun _ _ _=>by simp [Y,ABJM.threeBracket])
  obtain ⟨g,x,h⟩:=(ABJM.vacuum_iff_unitary_orbit_diagonal Y).mp vac
  exact ⟨g,fun i=>x i 0,h 0⟩
def relative {n:ℕ} (q:ℤ) (f:ColorMatrix n→ℂ):Prop:=
  ∀(g:UN n×UN n) (A:ColorMatrix n), f (bifundamental g A)=character g.1 g.2^q*f A
theorem det_cov {n:ℕ} (g:UN n×UN n) (A:ColorMatrix n):
    (bifundamental g A).det=character g.1 g.2*A.det := by
  simp only [bifundamental,character,Matrix.det_mul,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose];ring
theorem phase_test {n:ℕ} {q:ℤ} {f:ColorMatrix n→ℂ} (H:relative q f) (z:Fin n→Circle):
    f (Matrix.diagonal (fun i=>(z i:ℂ)))=(∏i,(z i:ℂ))^q*f 1 := by
  have h:=H (phaseUnitary z,1) 1
  simpa [bifundamental,character,phaseUnitary,Matrix.det_diagonal] using h
def productX (n:ℕ):MvPolynomial (Fin n) ℂ:=∏i:Fin n,MvPolynomial.X i
theorem eval_productX {n:ℕ} (v:Fin n→ℂ):
    MvPolynomial.eval v (productX n)=∏i,v i:=by simp [productX]
theorem positive_diag {n p:ℕ} (F:Poly n) (h:relative (p:ℤ) (value F)):
    onDiag F=(productX n)^p*MvPolynomial.C (value F 1) := by
  apply phase_ext;intro z
  rw [restrict_diag,map_mul,map_pow,eval_productX,MvPolynomial.eval_C]
  simpa only [zpow_natCast] using phase_test h z
/-- Every finite-rank one-letter holomorphic covariant of a given
    nonnegative determinant weight is a scalar multiple of det^p. -/
theorem classify {n p:ℕ} (F:Poly n) (h:relative (p:ℤ) (value F)) (A:ColorMatrix n):
    value F A=A.det^p*value F 1 := by
  obtain ⟨g,v,eq⟩:=biunitary A;rw [eq,h,det_cov,mul_pow]
  have d:=congrArg (MvPolynomial.eval v) (positive_diag F h)
  rw [restrict_diag,map_mul,map_pow,eval_productX,MvPolynomial.eval_C] at d
  rw [d,Matrix.det_diagonal,zpow_natCast,mul_assoc]
end AdS4CFT3.D4FluxHolomorphicSingleLetter
#print axioms AdS4CFT3.D4FluxHolomorphicSingleLetter.classify
