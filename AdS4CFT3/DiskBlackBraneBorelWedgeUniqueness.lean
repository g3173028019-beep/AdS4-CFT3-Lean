import AdS4CFT3.DiskBlackBraneEntropyVolumeRigidity
import Mathlib.MeasureTheory.Measure.Real

/-!
# Geometric uniqueness for actual Borel subsets, modulo null sets

A physical candidate can be specified simply as a Borel occupied subset
of the static cylinder. Its occupation indicator needs no analytic
certificates or boundary parametrization. The previous coordinate-volume
mismatch is exactly the measure of the symmetric difference, so equality
of relative current masses means that the competing region is the
entanglement wedge almost everywhere in the box.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval symmDiff
namespace AdS4CFT3.DiskThermal.BlackBrane

def referenceRegion (M R : ℝ) : Set SpatialPoint := {p | p.2.2≤properAltitude M R p.2.1}
def regionFill (A : Set SpatialPoint) : ℝ→ℝ→ℝ→ℝ := fun φ x z=>A.indicator 1 (φ,x,z)
def cylinderMeasure {M R : ℝ} (B : ExteriorBox M R) : Measure SpatialPoint :=
  (volume.restrict (Ioc 0 (2*π))).prod ((volume.restrict (Ioc B.a B.b)).prod (volume.restrict (Ioc B.lower B.upper)))

instance cylinderMeasure_finite {M R : ℝ} (B : ExteriorBox M R) : IsFiniteMeasure (cylinderMeasure B) := by
  unfold cylinderMeasure; infer_instance

theorem referenceRegion_meas {M R : ℝ} (hM : 0≤M) (hr : 0<R) : MeasurableSet (referenceRegion M R) :=
  measurableSet_le (measurable_snd.comp measurable_snd) ((properAltitude_measurable hM hr).comp (measurable_fst.comp measurable_snd))

theorem referenceRegion_indicator (M R : ℝ) : regionFill (referenceRegion M R)=referenceOccupancy M R := by
  funext φ x z; by_cases h : z≤properAltitude M R x
  · have H : (φ,x,z)∈referenceRegion M R := h
    simp [regionFill,referenceOccupancy,leafFill,h,indicator_of_mem H]
  · have H : (φ,x,z)∉referenceRegion M R := h
    simp [regionFill,referenceOccupancy,leafFill,h,indicator_of_notMem H]

theorem regionFill_borel {M R : ℝ} (B : ExteriorBox M R) {A : Set SpatialPoint} (meas : MeasurableSet A) :
    BorelOccupation B (regionFill A) := by
  refine ⟨measurable_const.indicator meas,?_⟩
  intro φ hφ x hx z hz
  by_cases h : (φ,x,z)∈A <;> simp [regionFill,h]

theorem boxIntegral_eq_product {M R K : ℝ} (B : ExteriorBox M R) {f : SpatialPoint→ℝ} (mf : Measurable f)
    (bd : ∀p,|f p|≤K) : boxTotal B f=∫p,f p ∂cylinderMeasure B := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2*π))
  let ν : Measure ℝ := volume.restrict (Ioc B.a B.b)
  let ξ : Measure ℝ := volume.restrict (Ioc B.lower B.upper)
  haveI : IsFiniteMeasure μ := by unfold μ; infer_instance
  haveI : IsFiniteMeasure ν := by unfold ν; infer_instance
  haveI : IsFiniteMeasure ξ := by unfold ξ; infer_instance
  have I : Integrable f (μ.prod (ν.prod ξ)) := Integrable.of_bound mf.aestronglyMeasurable K
    (Eventually.of_forall (fun p=>by simpa only [Real.norm_eq_abs] using bd p))
  have J (φ : ℝ) : Integrable (fun q:ℝ×ℝ=>f (φ,q)) (ν.prod ξ) :=
    Integrable.of_bound (mf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable K
      (Eventually.of_forall (fun q=>by simpa only [Real.norm_eq_abs] using bd (φ,q)))
  unfold boxTotal boxRay boxColumn
  simp only [intervalIntegral.integral_of_le B.radial.le,intervalIntegral.integral_of_le B.deep.le,
    intervalIntegral.integral_of_le (show (0:ℝ)≤2*π by positivity)]
  change (∫φ,∫x,∫z,f (φ,x,z) ∂ξ ∂ν ∂μ)=∫p,f p ∂μ.prod (ν.prod ξ)
  rw [integral_prod f I]
  apply integral_congr_ae; filter_upwards with φ
  exact (integral_prod _ (J φ)).symm

theorem mismatch_eq_symmDiff_measure {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {A : Set SpatialPoint}
    (aM : MeasurableSet A) : bulkMismatchMass B (regionFill A)=(cylinderMeasure B).real (A ∆ referenceRegion M R) := by
  let H := referenceRegion M R
  let D := A ∆ H
  have dM : MeasurableSet D := aM.symmDiff (referenceRegion_meas hM hr)
  have eq (φ x z : ℝ) : layerMismatch M R (regionFill A φ) x z=D.indicator (fun _=>1) (φ,x,z) := by
    have r := congrFun (congrFun (congrFun (referenceRegion_indicator M R) φ) x) z
    change regionFill H φ x z=leafFill M R x z at r
    unfold layerMismatch; rw [←r]
    by_cases a : (φ,x,z)∈A <;> by_cases b : (φ,x,z)∈H <;> simp [regionFill,D,symmDiff_def,a,b]
  have fm : Measurable (D.indicator (fun _=>(1:ℝ))) := measurable_const.indicator dM
  have bnd (p : SpatialPoint) : |D.indicator (fun _=>(1:ℝ)) p|≤1 := by by_cases i : p∈D <;> simp [i]
  have E := boxIntegral_eq_product B fm bnd
  change (∫φ in 0..2*π,∫x in B.a..B.b,∫z in B.lower..B.upper,layerMismatch M R (regionFill A φ) x z)=_
  simp_rw [eq]; exact E.trans (integral_indicator_one dM)

theorem geometric_minimizer_ae_unique {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {A : Set SpatialPoint}
    (aM : MeasurableSet A) (fin : BddAbove (currentScores B (regionFill A)))
    (attain : relativeCurrentMass B (regionFill A)=relativeCurrentMass B (referenceOccupancy M R)) :
    A =ᵐ[cylinderMeasure B] referenceRegion M R := by
  have V := current_minimizer_volume_unique B hM hr (regionFill_borel B aM) fin attain
  rw [mismatch_eq_symmDiff_measure B hM hr aM] at V
  rw [measureReal_eq_zero_iff] at V
  exact measure_symmDiff_eq_zero_iff.mp V

#print axioms geometric_minimizer_ae_unique
end AdS4CFT3.DiskThermal.BlackBrane
