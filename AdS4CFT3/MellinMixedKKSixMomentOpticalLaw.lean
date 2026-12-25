import AdS4CFT3.MellinMixedKKSixMomentAngularEnvelope
import AdS4CFT3.MellinMixedKKPhysicalChargeDensity
/-!
# The actual eleven-dimensional mixed cut as a six-datum charge transform

The formal angular measure is not a sixth-order fit. It is the physical
uniform angular variable of the exact logarithmic 11D scattering cut,
with u(t)=(1+t²)/2. After identifying its moments, the previous
distribution-independent rational enclosure applies at every 0<x<1.
-/
namespace AdS4CFT3.MellinMixedKKSixMomentOpticalLaw
open MeasureTheory Set Real Finset
open scoped Interval
open MellinMixedKKOpticalMoments (coord range_coord coord_cont kernel moment)
open MellinMixedKKAllEdgeOrders (ratio)
open MellinMixedKKSixMomentHermite (moments lower upper)
open MellinMixedKKSixMomentAngularEnvelope (Supported Six signal envelope)
noncomputable section

def angles:Measure ℝ:=volume.restrict (Ioc (0:ℝ) 1)
instance anglesFinite:IsFiniteMeasure angles:=by
  unfold angles;apply isFiniteMeasure_restrict.mpr;simp

theorem physical_support:Supported coord angles :=by
  unfold Supported angles
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
  exact range_coord ⟨ht.1.le,ht.2⟩

theorem physical_data:Six coord angles :=by
  intro j small
  have e:(∫t,coord t^j ∂angles)=moment j:=by unfold angles moment;rw [intervalIntegral.integral_of_le zero_le_one]
  rw [e,←MellinMixedKKPositiveEdgeData.actual_moments]
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=MellinMixedKKInwardJets.first_six
  rcases j with _|_|_|_|_|_|j <;> first | assumption | omega

theorem actual_signal {x:ℝ} (hx:0<x) (hu:x<1):ratio x/(7/8)=signal coord angles x :=by
  rw [MellinMixedKKOpticalMoments.stieltjes hx hu,intervalIntegral.integral_of_le zero_le_one];rfl

theorem resolved {x:ℝ} (hx:0<x) (hu:x<1):lower x≤ratio x/(7/8) ∧ ratio x/(7/8)≤upper x :=by
  rw [actual_signal hx hu];exact envelope coord_cont.measurable physical_support physical_data hx hu.le

/-- Even without access to the bulk's angular law, any other angular
distribution with those six moments differs by at most the explicit
charge-dependent width from the independently computed true cut. -/
theorem any_law {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsFiniteMeasure μ]
    {U:Ω→ℝ} (meas:Measurable U) (S:Supported U μ) (C:Six U μ) {x:ℝ} (hx:0<x) (hu:x<1):
    |signal U μ x-ratio x/(7/8)|≤MellinMixedKKSixMomentHermite.gap x :=by
  have a:=envelope meas S C hx hu.le
  have b:=resolved hx hu
  rw [←MellinMixedKKSixMomentHermite.exact_gap hx]
  exact abs_le.mpr ⟨by linarith only [a.1,b.2],by linarith only [a.2,b.1]⟩

#print axioms resolved
#print axioms any_law
end
end AdS4CFT3.MellinMixedKKSixMomentOpticalLaw
