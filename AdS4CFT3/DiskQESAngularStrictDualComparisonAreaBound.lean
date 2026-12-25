import AdS4CFT3.DiskQESAngularStrictFeasibleDualOptimalGap

/-!
# A uniformly strict feasible dual comparison gives true primal area coercivity
Scale a strict feasible current k up by 1/θ, θ<1,
while retaining physical admissibility (not its
divergence constraint). Integrated exact Fenchel
inequality then implies the original affine primal
energy is ≥(1−θ)A[u]−θ B[k/θ]. Because every
regularized primal minimizer has energy at most its
value at zero, their actual geometric finite area
defects are uniformly bounded. This is true area
coercivity, not H¹ quadratic coercivity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_strict_dual_can_scale_admissibly {k : DiskEnergyHilbert} {δ : ℝ}
    (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap k x):
    ∃θ:ℝ,0<θ ∧ θ<1 ∧ PhysicalDualCurrentAdmissible (θ⁻¹ • k) := by
  let d:=min δ (1/2)
  have D0:0<d:=lt_min D (by norm_num)
  have D1:d≤1/2:=min_le_right _ _
  let θ:=sqrt (1-d/2)
  have T:0<θ:=sqrt_pos.mpr (by linarith only [D1])
  have T2:θ^2=1-d/2:=sq_sqrt (by linarith only [D1])
  have T1:θ<1:=(sq_lt_sq₀ T.le zero_le_one).mp (by linarith only [T2,D0])
  refine ⟨θ,T,T1,?_⟩
  filter_upwards [G,Lp.coeFn_smul θ⁻¹ (k 0),Lp.coeFn_smul θ⁻¹ (k 1)] with x X R A
  have N:d≤actualWeakDualGap k x:=(min_le_left _ _).trans X
  unfold actualWeakDualGap at N
  change x.1^2*((((θ⁻¹ • k 0):DiskGradientL2) x)^2+(((θ⁻¹ • k 1):DiskGradientL2) x)^2)≤1
  rw [R,A,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos T)
  field_simp [T.ne']
  nlinarith only [N,T2,D0]

theorem actual_strict_comparison_primal_area_coercivity {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (k : DiskEnergyHilbert) (K : PhysicalAffineQESDualCertificate H P F eps k)
    {θ : ℝ} (T : 0<θ) (A : PhysicalDualCurrentAdmissible (θ⁻¹ • k))
    (u : periodicPhysicalClosure H P):
    (1-θ)*weakPhysicalAreaDefect u.1-θ*actualWeakAreaDualCost (θ⁻¹ • k)≤
      physicalUnnormalizedAffineEntropy H P F eps u := by
  have U:=actual_weak_area_fenchel_inequality (θ⁻¹ • k) u.1 A
  have B:=K.2 u
  have L:=mul_le_mul_of_nonneg_left U T.le
  rw [real_inner_smul_left k u.1 θ⁻¹,←mul_assoc, mul_inv_cancel₀ T.ne',one_mul] at L
  unfold physicalUnnormalizedAffineEntropy
  linarith only [L,B]

theorem actual_regularized_primal_original_energy_nonpositive {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (n : ℕ):
    physicalUnnormalizedAffineEntropy H P F eps (actualRegularizedPrimalSequence H P F eps n)≤0 := by
  have A:=actual_regularized_primal_sequence_original_entropy_upper H P F eps n
  have B:=actual_penalized_dual_values_nonneg H P F eps n
  linarith only [A,B]

theorem actual_regularized_primal_area_uniform_bound_of_strict_feasible {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (k : DiskEnergyHilbert) (K : PhysicalAffineQESDualCertificate H P F eps k)
    {δ : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap k x):
    ∃C≥0,∀n:ℕ,weakPhysicalAreaDefect (actualRegularizedPrimalSequence H P F eps n).1≤C := by
  obtain ⟨θ,T,T1,A⟩:=actual_strict_dual_can_scale_admissibly D G
  let C:=θ*actualWeakAreaDualCost (θ⁻¹ • k)/(1-θ)
  have C0:0≤C:=div_nonneg (mul_nonneg T.le (actual_weak_dual_cost_nonneg _ A)) (sub_pos.mpr T1).le
  refine ⟨C,C0,?_⟩
  intro n
  have L:=actual_strict_comparison_primal_area_coercivity H P F eps k K T A (actualRegularizedPrimalSequence H P F eps n)
  have U:=actual_regularized_primal_original_energy_nonpositive H P F eps n
  apply (le_div_iff₀ (sub_pos.mpr T1)).mpr
  nlinarith only [L,U]

#print axioms actual_regularized_primal_area_uniform_bound_of_strict_feasible
end AdS4CFT3.DiskQES.Angular
