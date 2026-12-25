import AdS4CFT3.ThermalHairBoundaryOpticalTime
import AdS4CFT3.ThermalHairCharacteristicChart
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Strong logarithmic BF traces in static versus advanced time

The advanced-time radius differs from constant boundary time by 1/r
at leading order. A varying logarithmic source is not automatically
invariant under such a change of slices: one must estimate the clock
shift times log(r) and the added radial slope r(DF)⁻¹ X_velocity.
The theorem shows that both vanish at the required BF strength.
Joint boundary asymptotics are explicit, rather than being inferred
from pointwise-in-time convergence on a moving diagonal.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

variable {R μ : ℝ} {D F U f : ℝ→ℝ} {z : QBFTrace}
variable {h : QBFArealChart→ℝ} {α β : ℝ→ℝ}

/-- Strong data near one boundary time: velocity need only have a
leading normalized BF amplitude, not an independently fixed response. -/
structure QCharJointTrace (μ v : ℝ) (h : QBFArealChart→ℝ) (α β : ℝ→ℝ) (da : ℝ) : Prop where
  response : Tendsto (fun x : ℝ×ℝ=>qBFScaledX (qBFFamilySlice h x.1) x.2-α x.1*qCutScaleLog μ x.2)
    ((𝓝 v) ×ˢ atTop) (𝓝 (β v))
  slope : Tendsto (fun x : ℝ×ℝ=>qCutScaleLog μ x.2*(qBFScaledY (qBFFamilySlice h x.1) x.2-α x.1))
    ((𝓝 v) ×ˢ atTop) (𝓝 0)
  velocity : Tendsto (fun x : ℝ×ℝ=>qBFScaledX (qBFParamPartial h x.1) x.2/qCutScaleLog μ x.2)
    ((𝓝 v) ×ˢ atTop) (𝓝 da)

lemma qChar_clock_ne_boundary (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z) (t : ℝ) :
    Tendsto (fun r=>t+qArealTortoise R D F r) atTop (𝓝[≠](t+qCharBoundaryTime R D F)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(qChar_clock_boundary N A).const_add t,?_⟩
  have H:=(qChar_boundary_optical_tail N A).eventually (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [H] with r val
  change t+qArealTortoise R D F r≠t+qCharBoundaryTime R D F
  intro eq; have j:=add_left_cancel eq
  simp only [j,sub_self,mul_zero,mem_Ioi,lt_self_iff_false] at val

lemma qChar_source_clock_error (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z)
    (t : ℝ) {da : ℝ} (H : HasDerivAt α da (t+qCharBoundaryTime R D F)) :
    Tendsto (fun r=>(α (t+qArealTortoise R D F r)-α (t+qCharBoundaryTime R D F))*qCutScaleLog μ r) atTop (𝓝 0) := by
  have sl:=H.tendsto_slope.comp (qChar_clock_ne_boundary N A t)
  have err:=(qChar_boundary_log_clock N A 1).neg
  have lim:=sl.mul err
  simp only [neg_zero,mul_zero] at lim
  apply lim.congr'
  filter_upwards [(qChar_clock_ne_boundary N A t).eventually self_mem_nhdsWithin] with r n
  change t+qArealTortoise R D F r≠t+qCharBoundaryTime R D F at n
  simp only [Function.comp_apply,slope_def_field,pow_one,Pi.neg_apply,sub_eq_zero] at *
  field_simp [sub_ne_zero.mpr n]; ring

lemma qChar_tilted_slope {τ : ℝ→ℝ} {r t : ℝ}
    (Z : HasDerivAt τ (qArealSpeed D F r)⁻¹ r) (C : DifferentiableAt ℝ h (t+τ r,r)) :
    qBFScaledY (qCharLift τ h t) r=qBFScaledY (qBFFamilySlice h (t+τ r)) r+
      r*(qArealSpeed D F r)⁻¹*qBFScaledX (qBFParamPartial h (t+τ r)) r := by
  unfold qBFScaledY
  rw [(qChar_curve_jet t Z C).deriv,(qBFrad_slice_jet C).deriv]
  unfold qBFScaledX qCharLift qBFFamilySlice; ring

theorem qChar_BF_time_covariance (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z)
    (C : ∀ v r,R<r → ContDiffAt ℝ 2 h (v,r)) (t : ℝ) {da : ℝ}
    (H : HasDerivAt α da (t+qCharBoundaryTime R D F))
    (B : QCharJointTrace μ (t+qCharBoundaryTime R D F) h α β da) :
    QBFScalarTraceAt μ (qCharLift (qArealTortoise R D F) h t) ⟨α (t+qCharBoundaryTime R D F),β (t+qCharBoundaryTime R D F)⟩ := by
  let τ:=qArealTortoise R D F
  have path:Tendsto (fun r : ℝ=>(t+τ r,r)) atTop ((𝓝 (t+qCharBoundaryTime R D F)) ×ˢ atTop):=
    ((qChar_clock_boundary N A).const_add t).prodMk tendsto_id
  have e:=qChar_source_clock_error N A t H
  constructor
  · have Z:=(B.response.comp path).add e
    rw [add_zero] at Z
    apply Z.congr'; filter_upwards with r
    dsimp only [Function.comp_apply,qBFScaledX,qCharLift,qBFFamilySlice,τ]; ring
  · have u:=(B.slope.comp path).add e
    have q:=((qChar_optical_uv_slope A).mul (bf_log_pow_over_r A.scale 2)).mul (B.velocity.comp path)
    have Z:=u.add q
    simp only [add_zero,mul_zero,zero_mul] at Z
    apply Z.congr'
    filter_upwards [eventually_gt_atTop R,(qBFLog_toTop A.scale).eventually (eventually_ne_atTop 0)] with r p k
    let x:=t+τ r
    rw [qChar_tilted_slope (qArealTortoise_jet N p) ((C x r p).differentiableAt (by norm_num))]
    dsimp only [Function.comp_apply]
    field_simp [(N.radius.trans p).ne',(N.positive r p).ne',k]; ring

#print axioms qChar_BF_time_covariance
end
end AdS4CFT3.Scalar.Thermal
