import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Strong logarithmic BF pair transport under a finite scale shift

A finite logarithmic scale shift changes the finite
response by σ α, while the strong normal remainder
still vanishes since the unscaled normal converges
to α. This applies to both independent static columns,
so the previously proved full matrix scheme covariance
is the consequence of the actual strong endpoint
condition, not a formal counterterm convention.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Complex
open scoped Topology

theorem strong_BF_log_shift_trace
    {L L':ℝ→ℂ} {X N:ℝ→ℂ} {α β σ:ℂ}
    (shift:∀ᶠ r in atTop,L' r=L r-σ)
    (F:Tendsto (fun r=>X r-L r*α) atTop (𝓝 β))
    (G:Tendsto (fun r=>L r*(N r-α)) atTop (𝓝 0))
    (normal:Tendsto N atTop (𝓝 α)):
    Tendsto (fun r=>X r-L' r*α) atTop (𝓝 (β+σ*α))∧
      Tendsto (fun r=>L' r*(N r-α)) atTop (𝓝 0):=by
  constructor
  · apply (F.add_const (σ*α)).congr'
    filter_upwards [shift] with r e
    rw [e]
    ring
  · have n:=normal.sub_const α
    have H:=G.sub (n.const_mul σ)
    simp only [sub_self,mul_zero,sub_zero] at H
    apply H.congr'
    filter_upwards [shift] with r e
    rw [e]
    ring

theorem actual_positive_BF_log_scale_difference {μ ν:ℝ} (mp:0<μ) (np:0<ν):
    ∀ᶠ r:ℝ in atTop,(Real.log (r/ν):ℂ)=(Real.log (r/μ):ℂ)-(Real.log (ν/μ):ℂ):=by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  rw [Real.log_div rp.ne' np.ne',Real.log_div rp.ne' mp.ne',Real.log_div np.ne' mp.ne']
  push_cast
  ring

#print axioms strong_BF_log_shift_trace
#print axioms actual_positive_BF_log_scale_difference
end AdS4CFT3.Scalar.Thermal.Homogeneous
