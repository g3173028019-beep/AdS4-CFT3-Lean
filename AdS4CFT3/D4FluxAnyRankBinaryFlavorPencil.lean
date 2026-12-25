import AdS4CFT3.D4FluxAnyRankPencilOperators
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! # Full flavor rotations of the finite-N polarized baryon multiplet

The n+1 generating operators of a repeated-flux color block are
matrix elements of a genuine binary form under any linear mixing
of the two physical matter matrices. This identifies the entire
flavor multiplet, not just its Cartan weights. Both affine charts,
all singular matrix pencils, and non-invertible substitutions are
included. Application to SU(2) is by restriction of this law. -/
noncomputable section
namespace AdS4CFT3.D4FluxAnyRankBinaryFlavorPencil
open Matrix Complex MvPolynomial
open ABJM (ColorMatrix)
open D4FluxAnyRankPencilOperators (pencil pm coefficients)
abbrev Form:=MvPolynomial (Fin 2) ℂ
abbrev Flavor:=Matrix (Fin 2) (Fin 2) ℂ
def entry {n:ℕ} (A B:ColorMatrix n):Matrix (Fin n) (Fin n) Form:=fun i j=>C (A i j)*X 0+C (B i j)*X 1
def binary {n:ℕ} (A B:ColorMatrix n):Form:=(entry A B).det
theorem evaluated {n:ℕ} (A B:ColorMatrix n) (v:Fin 2→ℂ):eval v (binary A B)=(v 0•A+v 1•B).det := by
  unfold binary;rw [RingHom.map_det];congr 1;apply Matrix.ext;intro i j
  simp [RingHom.mapMatrix_apply,Matrix.map_apply,entry];ring
theorem homogeneous {n:ℕ} (A B:ColorMatrix n):(binary A B).IsHomogeneous n := by
  rw [binary,Matrix.det_apply]
  apply IsHomogeneous.sum;intro σ _
  have H:(∏i:Fin n,entry A B (σ i) i).IsHomogeneous n:=by
    simpa using IsHomogeneous.prod (Finset.univ:Finset (Fin n)) (fun i=>entry A B (σ i) i) (fun _=>1)
      (fun i _=>(isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · simpa [hs] using H
  · simpa [hs] using H.neg
theorem affine {n:ℕ} (A B:ColorMatrix n):aeval ![Polynomial.X,1] (binary A B)=pencil A B := by
  let f:Form→ₐ[ℂ]Polynomial ℂ:=aeval ![Polynomial.X,1]
  change f.toRingHom (entry A B).det=(pm A B).det
  rw [RingHom.map_det];congr 1;apply Matrix.ext;intro i j
  simp [f,RingHom.mapMatrix_apply,Matrix.map_apply,entry,pm] <;>ring
theorem homogenized {n:ℕ} (A B:ColorMatrix n):(pencil A B).homogenize n=binary A B:=
  Polynomial.homogenize_eq_of_isHomogeneous (homogeneous A B) (affine A B)
def exponent (n:ℕ) (j:Fin (n+1)):Fin 2→₀ℕ:=Finsupp.equivFunOnFinite.symm ![n-j.val,j.val]
theorem coefficients_of_form {n:ℕ} (A B:ColorMatrix n) (j:Fin (n+1)):
    (binary A B).coeff (exponent n j)=coefficients A B j := by
  rw [←homogenized,Polynomial.coeff_homogenize];simp [exponent,coefficients,Nat.sub_add_cancel (show j.val≤n by omega)]
def mixed {n:ℕ} (g:Flavor) (A B:ColorMatrix n) (i:Fin 2):ColorMatrix n:=g i 0•A+g i 1•B
def vars (g:Flavor) (j:Fin 2):Form:=C (g 0 j)*X 0+C (g 1 j)*X 1
def rotate (g:Flavor):Form→ₐ[ℂ]Form:=aeval (vars g)
theorem covariance {n:ℕ} (g:Flavor) (A B:ColorMatrix n):
    binary (mixed g A B 0) (mixed g A B 1)=rotate g (binary A B) := by
  unfold binary;change _=(rotate g).toRingHom (entry A B).det
  rw [RingHom.map_det];congr 1;apply Matrix.ext;intro i j
  simp [entry,mixed,rotate,vars,RingHom.mapMatrix_apply,Matrix.map_apply];ring
theorem coefficient_transport {n:ℕ} (g:Flavor) (A B:ColorMatrix n) (j:Fin (n+1)):
    coefficients (mixed g A B 0) (mixed g A B 1) j=(rotate g (binary A B)).coeff (exponent n j) := by
  rw [←covariance,coefficients_of_form]
theorem flavor_composition (g h:Flavor):rotate (g*h)=(rotate g).comp (rotate h) := by
  apply MvPolynomial.algHom_ext;intro j;simp [rotate,vars,Matrix.mul_apply,Fin.sum_univ_two];ring
theorem flavor_identity:rotate 1=AlgHom.id ℂ Form := by
  apply MvPolynomial.algHom_ext;intro j;fin_cases j <;>simp [rotate,vars,Matrix.one_apply]
end AdS4CFT3.D4FluxAnyRankBinaryFlavorPencil
#print axioms AdS4CFT3.D4FluxAnyRankBinaryFlavorPencil.coefficient_transport
