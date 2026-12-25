import AdS4CFT3.DiskBlackBraneFoldAtlas
import AdS4CFT3.DiskBlackBranePlanarAreaMetric

/-!
# Compact 2D minimality beyond both the polar-star and vertical-graph classes

A smooth separating patch may fold over the boundary plane. For almost
every radial slice on a compact base annulus, finitely many bands of
ordered alternating sheets suffice; their number and fold radii may vary
with azimuth. This file treats explicit all-ray atlases (no implicit
topological or Sard-theorem assumption). The total area is an integral
of *unsigned* pullback metric area. A single genuine finite-width fold
makes the total area strictly larger if the ray area is continuous.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

structure AzimuthFoldAtlas (X : Type*) (M R a b : ℝ) where
  count : ℝ→ℕ
  slice : (φ : ℝ)→FoldAtlas X M R (count φ)
  lower : ∀φ∈Icc 0 (2*π),(slice φ).cuts 0=a
  upper : ∀φ∈Icc 0 (2*π),(slice φ).cuts (count φ)=b
  angularD : ∀φ∈Ioo 0 (2*π),∀j<count φ,∀i x,x∈Ioo ((slice φ).cuts j) ((slice φ).cuts (j+1)) →
    HasDerivAt (fun θ=>(slice θ).height j i x) ((slice φ).angular j i x) φ
  seamCount : count 0=count (2*π)
  seamCuts : (slice 0).cuts=(slice (2*π)).cuts
  seamStack : (slice 0).stack=(slice (2*π)).stack
  seamHeight : (slice 0).height=(slice (2*π)).height
  areaFinite : IntervalIntegrable (fun φ=>(slice φ).area) volume 0 (2*π)

namespace AzimuthFoldAtlas
variable {X : Type*} {M R a b : ℝ}

def area (P : AzimuthFoldAtlas X M R a b) := ∫φ in (0:ℝ)..2*π,(P.slice φ).area
def reverseCost (P : AzimuthFoldAtlas X M R a b) := ∫φ in (0:ℝ)..2*π,(P.slice φ).reverseCost

theorem slice_minimum (P : AzimuthFoldAtlas X M R a b) (hM : 0≤M) (hr : 0<R) (ha : a∈Ioo (0:ℝ) R)
    {φ : ℝ} (hφ : φ∈Icc 0 (2*π)) : leafAnnulusRayArea M R a b≤(P.slice φ).area := by
  have E := altitude_exterior hM hr ha
  have A := (P.slice φ).least_area hM hr _ E
  rw [P.lower φ hφ,P.upper φ hφ] at A
  linarith only [A,(P.slice φ).reverseCost_nonneg hM hr]

theorem compact_folded_minimum (P : AzimuthFoldAtlas X M R a b) (hM : 0≤M) (hr : 0<R) (ha : a∈Ioo (0:ℝ) R) :
    2*π*leafAnnulusRayArea M R a b≤P.area := by
  have H := intervalIntegral.integral_mono_on (show (0:ℝ)≤2*π by positivity)
    (f:=fun _=>leafAnnulusRayArea M R a b) intervalIntegrable_const P.areaFinite (fun φ h=>P.slice_minimum hM hr ha h)
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,area] using H

theorem compact_folded_cost (P : AzimuthFoldAtlas X M R a b) (hM : 0≤M) (hr : 0<R) (ha : a∈Ioo (0:ℝ) R)
    (fin : IntervalIntegrable (fun φ=>(P.slice φ).reverseCost) volume 0 (2*π)) :
    2*π*leafAnnulusRayArea M R a b+P.reverseCost≤P.area := by
  have H := intervalIntegral.integral_mono_on (show (0:ℝ)≤2*π by positivity) (intervalIntegrable_const.add fin) P.areaFinite
    (fun φ h=>by
      have Q := (P.slice φ).least_area hM hr _ (altitude_exterior hM hr ha)
      rw [P.lower φ h,P.upper φ h] at Q; exact Q)
  change (∫φ in (0:ℝ)..2*π,leafAnnulusRayArea M R a b+(P.slice φ).reverseCost)≤P.area at H
  rwa [intervalIntegral.integral_add intervalIntegrable_const fin,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H

theorem strict_if_folded (P : AzimuthFoldAtlas X M R a b) (hM : 0≤M) (hr : 0<R) (ha : a∈Ioo (0:ℝ) R)
    (cont : ContinuousOn (fun φ=>(P.slice φ).area) (Icc 0 (2*π)))
    {φ : ℝ} (hφ : φ∈Icc 0 (2*π)) {j : ℕ} (hj : j<P.count φ) {i k : X} {t : SheetStack X}
    (fold : (P.slice φ).stack j=.prepend i k t) :
    2*π*leafAnnulusRayArea M R a b<P.area := by
  have U := (P.slice φ).strict_of_fold hM hr _ (altitude_exterior hM hr ha) hj fold
  rw [P.lower φ hφ,P.upper φ hφ] at U
  have H := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f:=fun _=>leafAnnulusRayArea M R a b)
    (show (0:ℝ)<2*π by positivity) continuousOn_const cont
    (fun θ hx=>P.slice_minimum hM hr ha (Ioc_subset_Icc_self hx)) ⟨φ,hφ,U⟩
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,area] using H

end AzimuthFoldAtlas
#print axioms AzimuthFoldAtlas.compact_folded_minimum
#print axioms AzimuthFoldAtlas.strict_if_folded
end AdS4CFT3.DiskThermal.BlackBrane
