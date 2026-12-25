import AdS4CFT3.D4VacuumActualHessian
import AdS4CFT3.D4VacuumSixPolarizations

/-! # Vacuum Hessian without assuming color-diagonal input

The archived simultaneous *biunitary* vacuum theorem picks two
possibly different color bases. Both fluctuation matrices and their
conjugated partners must be transported with the same basis change;
Weyl permutations and choice of diagonal gauge cannot affect the
answer. No assertion here diagonalizes four arbitrary interacting
matrices away from the vacuum. -/
noncomputable section
namespace AdS4CFT3.D4VacuumBiunitaryHessian
open Matrix
open ABJM (UN ColorMatrix bifundamental hilbertSchmidtSq normalizedPotential)
open D4CollectiveCSDiagonalVacua (V)
open D4VacuumMatterVariation (Field Tensor raw tangent project size quadratic)
open D4VacuumColorBlocks (diagonalField block)
open D4VacuumFinitePotential (blockValue)
open D4VacuumActualHessian (path)
def transform {n : ℕ} (p : UN n × UN n) (Y : Field n) : Field n :=fun a=>bifundamental p (Y a)
def onTensor {n : ℕ} (p : UN n × UN n) (T : Tensor n) : Tensor n :=fun b c d=>bifundamental p (T b c d)

theorem comp {n : ℕ} (p q : UN n × UN n) (Y : Field n) :
    transform p (transform q Y)=transform (p*q) Y := by funext a;exact (ABJM.bifundamental_comp ..).symm
theorem unit {n : ℕ} (Y : Field n) : transform 1 Y=Y := by funext a;apply ABJM.bifundamental_identity
theorem transportBack {n : ℕ} (p : UN n × UN n) (Z : Field n) :
    transform p (transform p⁻¹ Z)=Z := by rw [comp,mul_inv_cancel,unit]

def actionLinear {n : ℕ} (p : UN n × UN n) : ColorMatrix n→ₗ[ℝ]ColorMatrix n where
  toFun:=bifundamental p
  map_add' _ _:=by simp [bifundamental,mul_add,add_mul]
  map_smul' _ _:=by simp [bifundamental,Matrix.smul_mul,Matrix.mul_smul]

theorem hs_trace {n : ℕ} (A : ColorMatrix n) : (hilbertSchmidtSq A:ℂ)=(A*star A).trace := by
  simp only [hilbertSchmidtSq,trace,diag,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,Complex.ofReal_sum,D4CollectiveHiggsGram.star_norm]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring

theorem hs_invariant {n : ℕ} (p : UN n × UN n) (A : ColorMatrix n) :
    hilbertSchmidtSq (bifundamental p A)=hilbertSchmidtSq A := by
  apply Complex.ofReal_injective
  simpa only [hs_trace] using ABJM.meson_invariant p A A

theorem size_invariant {n : ℕ} (p : UN n × UN n) (T : Tensor n) : size (onTensor p T)=size T := by
  simp [size,onTensor,hs_invariant]

theorem raw_transforms {n : ℕ} (p : UN n × UN n) (Y : Field n) :
    raw (transform p Y)=onTensor p (raw Y) := by
  funext b c d;apply ABJM.bracket_covariant

theorem tangent_transforms {n : ℕ} (p : UN n × UN n) (Y Z : Field n) :
    tangent (transform p Y) (transform p Z)=onTensor p (tangent Y Z) := by
  funext b c d;simp only [tangent,transform,onTensor,ABJM.bracket_covariant]
  change actionLinear p _+actionLinear p _+actionLinear p _=actionLinear p (_+_+_)
  simp only [map_add]

theorem proj_transforms {n : ℕ} (p : UN n × UN n) (T : Tensor n) :
    project n (onTensor p T)=onTensor p (project n T) := by
  have tr (b:Fin 4) : D4VacuumMatterVariation.trace (onTensor p T) b=
      actionLinear p (D4VacuumMatterVariation.trace T b) := by
    simp only [D4VacuumMatterVariation.trace,map_sum];rfl
  funext b c d
  change 2 • (actionLinear p (T b c d))-
    (if b=c then D4VacuumMatterVariation.trace (onTensor p T) d else 0)+
    (if b=d then D4VacuumMatterVariation.trace (onTensor p T) c else 0)=
    actionLinear p (2 • T b c d-(if b=c then D4VacuumMatterVariation.trace T d else 0)+
      (if b=d then D4VacuumMatterVariation.trace T c else 0))
  simp only [tr,map_add,map_sub,map_nsmul];split_ifs <;> simp

theorem action_invariant {n : ℕ} (p : UN n × UN n) (Y : Field n) :
    normalizedPotential (transform p Y)=normalizedPotential Y := by
  rw [D4VacuumMatterVariation.actual_potential,D4VacuumMatterVariation.actual_potential Y,
    raw_transforms,proj_transforms,size_invariant]

theorem Hessian_invariant {n : ℕ} (p : UN n × UN n) (Y Z : Field n) :
    quadratic (transform p Y) (transform p Z)=quadratic Y Z := by
  simp only [quadratic,tangent_transforms,proj_transforms,size_invariant]

/-- One and the same diagonal gauge gives the answer for *all*
possible non-diagonal source directions at an arbitrary vacuum. -/
theorem every_vacuum {n : ℕ} {Y : Field n} (vac : normalizedPotential Y=0) :
    ∃ (p : UN n × UN n) (v : Fin n→V), Y=transform p (diagonalField v) ∧
    ∀ Z : Field n,deriv (deriv (path Y Z)) 0=2*∑ i,∑ j,
      if i < j then blockValue (v i) (v j) (block (transform p⁻¹ Z) i j) else 0 := by
  obtain ⟨p,v,e⟩:=(ABJM.vacuum_iff_unitary_orbit_diagonal Y).mp vac
  have frame : Y=transform p (diagonalField v):=funext e
  refine ⟨p,v,frame,fun Z=>?_⟩
  rw [(D4VacuumActualHessian.actual vac Z).2]
  have equiv:quadratic Y Z=quadratic (diagonalField v) (transform p⁻¹ Z):=by
    calc
      _ = quadratic (transform p (diagonalField v)) (transform p (transform p⁻¹ Z)):=by rw [← frame,transportBack]
      _ = _:=Hessian_invariant _ _ _
  rw [equiv,D4VacuumFinitePotential.all_pairs]

/-- Distinct simultaneous diagonalizations cannot alter the
unordered physical perturbation energy, even at repeated color
eigenvalues, where the residual mixing need not be discrete. -/
theorem independent_of_frame {n : ℕ} (p q : UN n × UN n) (v w : Fin n→V)
    (same : transform p (diagonalField v)=transform q (diagonalField w)) (Z : Field n) :
    (∑ i,∑ j,if i < j then blockValue (v i) (v j) (block (transform p⁻¹ Z) i j) else 0)=
    ∑ i,∑ j,if i < j then blockValue (w i) (w j) (block (transform q⁻¹ Z) i j) else 0 := by
  rw [← D4VacuumFinitePotential.all_pairs,← D4VacuumFinitePotential.all_pairs,
    ← Hessian_invariant p,← Hessian_invariant q (diagonalField w),transportBack,transportBack,same]

end AdS4CFT3.D4VacuumBiunitaryHessian
#print axioms AdS4CFT3.D4VacuumBiunitaryHessian.every_vacuum
