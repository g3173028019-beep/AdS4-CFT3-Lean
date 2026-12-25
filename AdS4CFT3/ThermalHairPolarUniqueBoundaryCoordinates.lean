import AdS4CFT3.ThermalHairPolarCanonicalChartIndependence
import AdS4CFT3.ThermalHairPolarRegularHairIncomingFamily
import AdS4CFT3.ThermalHairPolarOpticalEndFromRates

/-!
# Canonical five-dimensional boundary data of a normalized finite-hair exterior wave

Define the spectral data by the true field equations and its advanced
regular amplitudes, allowing any auxiliary horizon metric, cutoff and
analytic construction. The normalized wave is unique on the exterior
even when the two constructions use different apertures. Its three
metric limits and the two genuine BF coefficients are consequently
unique. The logarithmic slope is extracted before comparing finite
parts; comparing only the two subtracted limits would be insufficient.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer
open scoped Topology

theorem boundary_coordinate_uniqueness {R : ℝ} {z : ℂ} {w u : ℝ→Cell} {q e : Cell} {s : ℝ→ℝ}
    (equal : EqOn w u (Ioi R)) (M : MetricTrace z w (q 0) (q 1) (q 2)) (N : MetricTrace z u (e 0) (e 1) (e 2))
    (X : BFPacket (reField (fun r=>Real.log (r/1))) (reField (fun r=>r^(3/2:ℝ))) (reField s) w (q 3) (q 4))
    (Y : BFPacket (reField (fun r=>Real.log (r/1))) (reField (fun r=>r^(3/2:ℝ))) (reField s) u (e 3) (e 4)) : q=e :=by
  have h:w=ᶠ[atTop]u:=(eventually_gt_atTop R).mono fun r er=>equal er
  have m:q 0=e 0:=tendsto_nhds_unique (M.angular.congr' (by filter_upwards [h] with r f;rw [f])) N.angular
  have n:q 1=e 1:=tendsto_nhds_unique (M.lapse.congr' (by filter_upwards [h] with r f;rw [f])) N.lapse
  have j:q 2=e 2:=tendsto_nhds_unique (M.current.congr' (by filter_upwards [h] with r f;rw [f,m])) N.current
  have L:=actual_log_scale (μ:=1) zero_lt_one
  have a:q 3=e 3:=tendsto_nhds_unique ((X.scaled L).congr' (by filter_upwards [h] with r f;dsimp only [fieldX];rw [f])) (Y.scaled L)
  have b:q 4=e 4:=tendsto_nhds_unique (X.response.congr' (by filter_upwards [h] with r f;rw [f,a])) Y.response
  funext i;fin_cases i <;> assumption

def BoundaryChannels.readings (U : BoundaryChannels) (z : ℂ) : Cell:=pack (U.m z) (U.h z) (U.j z) (U.alpha z) (U.beta z)

theorem BoundaryChannels.readings_analytic {U : BoundaryChannels} {z : ℂ} (a : U.IsAnalyticAt z) :
    AnalyticAt ℂ U.readings z :=by
  apply ContDiffAt.analyticAt;apply contDiffAt_pi.mpr;intro i;fin_cases i
  · exact a.m.contDiffAt
  · exact a.h.contDiffAt
  · exact a.j.contDiffAt
  · exact a.alpha.contDiffAt
  · exact a.beta.contDiffAt

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

def PhysicalReadings (lam : ℝ) (z C V : ℂ) (q : Cell) :=
  ∃b : ℝ,∃G : HorizonMetric R b k d s,∃w : ℝ→Cell,
    ExteriorRegular k (canonicalSlab H.tip G) g γ lam d s Z φ p τ C V z w ∧ MetricTrace z w (q 0) (q 1) (q 2) ∧
      BFPacket (reField (fun r=>Real.log (r/1))) (reField (fun r=>r^(3/2:ℝ))) (reField s) w (q 3) (q 4)

theorem unique_boundary_readings (lp : 0<lam) {z C V : ℂ} (hz : 0≤z.re) {q e : Cell}
    (A : H.PhysicalReadings lam z C V q) (B : H.PhysicalReadings lam z C V e) : q=e :=by
  obtain ⟨b,G,w,W,M,X⟩:=A
  obtain ⟨c,J,u,U,N,Y⟩:=B
  have u':=regular_chart_transfer H.tip J G U
  have same:=aperture_independent G (canonical_normalization H.tip G) H.tip.lapseTipPos lp H.chart hz W u'
  exact boundary_coordinate_uniqueness same M N X Y

end StationaryHair
#print axioms StationaryHair.unique_boundary_readings
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
