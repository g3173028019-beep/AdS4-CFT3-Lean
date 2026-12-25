import AdS4CFT3.DiskQESAngularDualMinimumOrthogonality
import AdS4CFT3.DiskQESAngularCompactPhysicalDualCurrent

/-!
# Physical compact divergence-free current tests of the optimal inverse field
The actual Green identity implies every real compact
periodic divergence-free current lies in the actual
orthogonal complement of the complete gradient space.
A bounded-scaled such variation is therefore an
admissible signed dual perturbation at a uniformly
subcritical optimal current. Orthogonality to these
physical variations is an actual weak inverse-gradient
curl condition. It does not alone prove the remaining
global density/axis/rim reconstruction.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_compact_divergence_free_current_orthogonal {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K)
    (Z : ∀x:ℝ×ℝ,compactCurrentRadialDiv J x+compactCurrentAngularDiv K x=0):
    compactPhysicalDualCurrent S∈(periodicPhysicalClosure H P)ᗮ := by
  apply ((periodicPhysicalClosure H P).mem_orthogonal' _).mpr
  intro v V
  let w:periodicPhysicalClosure H P:=⟨v,V⟩
  have A:=actual_compact_dual_current_full_balance H P S (eps:=1) zero_lt_one w
  have E:compatibleNonradialFluxSource 1 J K=fun _=>0:=by
    funext x
    unfold compatibleNonradialFluxSource
    rw [Z x,zero_div]
  have F:actualCompactCurrentStateForce S 1=0:=by
    apply Lp.ext
    have A:((actualCompactCurrentStateForce S 1):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] compatibleNonradialFluxSource 1 J K:=
      (actual_compact_current_source_memLp S 1).coeFn_toLp
    rw [E] at A
    exact A.trans (Lp.coeFn_zero ℝ 2 diskMeasure).symm
  rw [F,inner_zero_left,mul_zero,add_zero] at A
  exact A

theorem actual_compact_current_scaled_variation_bound {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) {M : ℝ} (M0 : 0≤M)
    (B : ∀t∈Ioo (0:ℝ) 1,∀φ,t^2*((J t φ)^2/radialWeight t+(K t φ)^2/angularWeight t)≤M^2):
    boundedScaledDualVariation (compactPhysicalDualCurrent S) M := by
  refine ⟨M0,?_⟩
  obtain ⟨R,A⟩:=actual_compact_physical_dual_current_reps S
  filter_upwards [R,A,ae_actual_depth] with x U V X
  rw [U,V,div_pow,div_pow,sq_sqrt (show 0≤radialWeight x.1 from
    (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le),
    sq_sqrt (show 0≤angularWeight x.1 from (one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le)]
  exact B x.1 X x.2

theorem actual_dual_optimal_inverse_compact_divergence_free_test {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (j : DiskEnergyHilbert) (D0 : PhysicalAffineQESDualCertificate H P F eps j)
    (U : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    {δ : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x)
    {a b : ℝ} {J K : ℝ→ℝ→ℝ} (S : CompactPhysicalCurrentData a b J K)
    (Z : ∀x:ℝ×ℝ,compactCurrentRadialDiv J x+compactCurrentAngularDiv K x=0)
    {M : ℝ} (M0 : 0≤M)
    (B : ∀t∈Ioo (0:ℝ) 1,∀φ,t^2*((J t φ)^2/radialWeight t+(K t φ)^2/angularWeight t)≤M^2):
    inner ℝ (actualWeakDualInverseGradient j D G) (compactPhysicalDualCurrent S)=0 :=
  actual_dual_optimal_inverse_orthogonal_bounded_variation H P F eps j D0 U D G _ 
    (actual_compact_current_scaled_variation_bound S M0 B) (actual_compact_divergence_free_current_orthogonal H P S Z)

#print axioms actual_dual_optimal_inverse_compact_divergence_free_test
end AdS4CFT3.DiskQES.Angular
