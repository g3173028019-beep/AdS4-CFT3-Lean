import AdS4CFT3.DiskQESAngularExactAreaSubquadratic
import AdS4CFT3.DiskQESAngularRadialQuadraticStateEntropy

/-!
# A negative supplied quadratic state model need not have a global minimum
The area-alone large-amplitude quadratic coefficient is
zero for every complete physical gradient direction.
For a negative supplied state quadratic coefficient,
the generalized entropy along any direction of nonzero
actual reconstructed height has strictly negative
large-amplitude quadratic coefficient. Therefore it
has no lower bound on the full periodic weak space,
even when a small exact stationary QES is constructed.
This is a precise warning against interpreting a
negative-curvature local approximation as a globally
convex state entropy or imposing global coercivity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular

theorem physical_signed_quadratic_entropy_ray_scaling {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (l eps : ℝ) (v : periodicPhysicalClosure H P):
    Tendsto (fun c:ℝ=>actualExactWeakGeneralizedEntropy H P (physicalLocalQuadraticStateEntropy F l) (c • v) eps/c^2)
      atTop (𝓝 (l*‖periodicHeightOperator H P v‖^2/2)) := by
  let z:=periodicHeightOperator H P v
  have A: Tendsto (fun c:ℝ=>weakPhysicalAreaDefect (c • v.1)/c^2/eps) atTop (𝓝 0):=by
    simpa only [zero_div] using (actual_weak_large_scale_area_subquadratic v.1).div_const eps
  have B:Tendsto (fun c:ℝ=>inner ℝ F z/c) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have E: Tendsto (fun c:ℝ=>weakPhysicalAreaDefect (c • v.1)/c^2/eps+inner ℝ F z/c+l*‖z‖^2/2)
      atTop (𝓝 (l*‖z‖^2/2)):=by
    simpa only [add_zero,zero_add] using (A.add B).add_const (l*‖z‖^2/2)
  apply E.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with c C
  have C0:0<c:=by linarith only [C]
  unfold actualExactWeakGeneralizedEntropy physicalLocalQuadraticStateEntropy
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  change weakPhysicalAreaDefect (c • v.1)/c^2/eps+inner ℝ F z/c+l*‖z‖^2/2=
    (weakPhysicalAreaDefect (c • v.1)/eps+(c*inner ℝ F z+l*(c*(c*‖z‖^2))/2))/c^2
  field_simp [C0.ne'] <;>ring

theorem actual_negative_quadratic_state_entropy_not_bounded_below {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {l : ℝ} (L : l<0)
    (eps : ℝ) (v : periodicPhysicalClosure H P) (Z : periodicHeightOperator H P v≠0):
    ¬∃m:ℝ,∀w:periodicPhysicalClosure H P,
      m≤actualExactWeakGeneralizedEntropy H P (physicalLocalQuadraticStateEntropy F l) w eps := by
  rintro ⟨m,M⟩
  have A:=physical_signed_quadratic_entropy_ray_scaling H P F l eps v
  have B:Tendsto (fun c:ℝ=>m/c^2) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have E:∀ᶠc:ℝ in atTop,m/c^2≤
      actualExactWeakGeneralizedEntropy H P (physicalLocalQuadraticStateEntropy F l) (c • v) eps/c^2:=by
    exact Eventually.of_forall fun c=>div_le_div_of_nonneg_right (M (c • v)) (sq_nonneg c)
  have Q:=le_of_tendsto_of_tendsto B A E
  have N:=norm_pos_iff.mpr Z
  have C:l*‖periodicHeightOperator H P v‖^2/2<0:=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos L (sq_pos_of_pos N)) (by norm_num)
  exact (not_le.mpr C) Q

#print axioms physical_signed_quadratic_entropy_ray_scaling
#print axioms actual_negative_quadratic_state_entropy_not_bounded_below
end AdS4CFT3.DiskQES.Angular
