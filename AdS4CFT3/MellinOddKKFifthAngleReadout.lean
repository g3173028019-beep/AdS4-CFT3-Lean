import AdS4CFT3.MellinOddKKFifthCompleteMatch
import AdS4CFT3.MellinOddKKFiniteAngleThreshold
import AdS4CFT3.MellinOddKKFiniteFifthDetector
import AdS4CFT3.MellinMixedKKSixMomentResolution
import AdS4CFT3.MellinMixedKKCalibratedEnvelope
/-!
# Sharp angular observability and folded charge acceptance from the CFT

Observed means that the six angular moments are limits of finite
vertex-restored *actual* primary scans. No optical moment value is
supplied in this predicate. For such Borel angular laws the lower and
upper 11D Stieltjes enclosures are attained and the entire interval is
possible, while the mass-normalized KK predictor is highly accurate.
This neither proves nor assumes full angular-law equality.
-/
namespace AdS4CFT3.MellinOddKKFifthAngleReadout
open MeasureTheory Set Filter Real
open scoped Topology
open MellinMixedKKSixMomentAngularEnvelope (Supported Six signal)
open MellinOddKKFifthCompleteMatch (certified)
open MellinOddKKFifthShellInputs (data)
open MellinMixedKKSixMomentHermite (moments lower upper)
open MellinMixedKKPhysicalDetectors (observe selection)
open MellinMixedKKPhysicalChargeDensity (physical predicted)
noncomputable section

def Observed (μ:Measure ℝ):Prop:=∀j:ℕ,j≤5→Tendsto (fun m=>data m j) atTop (𝓝 (∫u,u^j ∂μ))
def possible (x y:ℝ):Prop:=∃μ:Measure ℝ,IsProbabilityMeasure μ ∧ Supported id μ ∧ Observed μ ∧ signal id μ x=y

theorem readout (μ:Measure ℝ):Observed μ ↔ Six id μ :=by
  constructor
  · intro h j hj;exact tendsto_nhds_unique (h j hj) (MellinOddKKFifthShellInputs.limits certified j hj)
  · intro h j hj;rw [show (∫u,u^j ∂μ)=moments j from h j hj];exact MellinOddKKFifthShellInputs.limits certified j hj

theorem full_interval {x y:ℝ} (hx:0<x) (hu:x<1):possible x y ↔ y∈Icc (lower x) (upper x) :=by
  constructor
  · rintro ⟨μ,P,S,O,rfl⟩
    letI:=P
    exact MellinMixedKKSixMomentAngularEnvelope.envelope measurable_id S ((readout μ).1 O) hx hu.le
  · intro h
    obtain ⟨n,r,e⟩:=(MellinMixedKKSixMomentResolution.exact_interval hx hu).2 h
    let μ:=r.law.map r.node
    have nm:Measurable r.node:=measurable_of_countable _
    have P:IsProbabilityMeasure μ:=(Measure.isProbabilityMeasure_map_iff nm.aemeasurable).2 inferInstance
    have S:Supported id μ:=(ae_map_iff nm.aemeasurable measurableSet_Icc).2 r.supported
    refine ⟨μ,P,S,(readout μ).2 ?_,?_⟩
    · intro j hj;change (∫u,u^j ∂r.law.map r.node)=_
      rw [integral_map (μ:=r.law) (f:=fun u:ℝ=>u^j) nm.aemeasurable (by fun_prop),r.integrate]
      exact r.reproduce j hj
    · change (∫u,1/(1-(1-x)*u) ∂r.law.map r.node)=y
      have hf:Measurable (fun u:ℝ=>1/(1-(1-x)*u)):=
        measurable_const.div (measurable_const.sub (measurable_const.mul measurable_id))
      rw [integral_map (μ:=r.law) (f:=fun u:ℝ=>1/(1-(1-x)*u)) nm.aemeasurable hf.aestronglyMeasurable]
      exact e

theorem finite_distribution_iff {m:ℕ} (hm:5≤m):
    (∃μ:Measure ℝ,MellinOddKKFiniteAngleThreshold.model m μ) ↔ 354≤m :=
  MellinOddKKFiniteAngleThreshold.feasible_iff certified hm

theorem finite_detector {m:ℕ} (hm:12≤m) {s:Set ℝ} (hs:MeasurableSet s):
    |observe (selection s hs) (predicted (data m) 6) 0 1-observe (selection s hs) physical 0 1|<1/700 :=
  MellinOddKKFiniteFifthDetector.twelve certified hm hs

theorem limiting_detector {s:Set ℝ} (hs:MeasurableSet s):
    (∀j:ℕ,j≤5→Tendsto (fun m=>data m j) atTop (𝓝 (moments j))) ∧
     |observe (selection s hs) MellinMixedKKCalibratedEnvelope.six.density 0 1-
       observe (selection s hs) physical 0 1|<1/2450000 :=
  ⟨MellinOddKKFifthShellInputs.limits certified,MellinMixedKKCalibratedEnvelope.every_selection hs⟩

#print axioms full_interval
#print axioms finite_distribution_iff
#print axioms limiting_detector
end
end AdS4CFT3.MellinOddKKFifthAngleReadout
