import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripPolarFourth
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusTwoPhysicalCharts
/-! Both actual root charts are simultaneously pole-free about every Fourier center, with analytic physical density entries and causal equality. -/
noncomputable section
set_option maxHeartbeats 165000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

namespace TwoPolarCharts
variable {a K:ℝ} {ha:0≤a} {hot:a<3}

def incomingDomain (A:TwoPolarCharts a K ha hot):Set ℂ:={s|
  s∈A.plus.incomingDomain K (rootP a K)∧s∈A.minus.incomingDomain K (rootM a K)∧
    chartPolarSource A.plus K (rootP a K) s≠0∧chartPolarSource A.minus K (rootM a K) s≠0}

theorem incoming_density_causal (A:TwoPolarCharts a K ha hot) (Ha:0<a) (K0:0<K) {s:ℂ}
    (P:s∈A.incomingDomain) (S:s∈closedRight) (ν:ℝ):
    A.densities ν s=Polar.densityResponse ha hot K0 S ν:=by
  unfold densities Polar.densityResponse
  rw [actual_incoming_causal_response Ha hot K0 (roots ha K0.le).1 A.plus P.1 S P.2.2.1,
    actual_incoming_causal_response Ha hot K0 (roots ha K0.le).2 A.minus P.2.1 S P.2.2.2]
  simp only [Polar.response,neg_neg];rfl

theorem incoming_density_analytic (A:TwoPolarCharts a K ha hot) {s:ℂ} (P:s∈A.incomingDomain) (ν:ℝ):
    AnalyticAt ℂ (fun z=>(A.densities ν z).energyMetric) s∧
    AnalyticAt ℂ (fun z=>(A.densities ν z).energyElectric) s∧
    AnalyticAt ℂ (fun z=>(A.densities ν z).densityMetric) s∧
    AnalyticAt ℂ (fun z=>(A.densities ν z).densityElectric) s:=by
  obtain ⟨UP,VP⟩:=incoming_polar_analytic_coefficients A.plus P.1
  obtain ⟨UM,VM⟩:=incoming_polar_analytic_coefficients A.minus P.2.1
  have X:AnalyticAt ℂ (fun z=>-chartPolarResponse A.plus K (rootP a K) z) s:=(VP.neg.div UP P.2.2.1).neg
  have Y:AnalyticAt ℂ (fun z=>-chartPolarResponse A.minus K (rootM a K) z) s:=(VM.neg.div UM P.2.2.2).neg
  exact density_trace_analytic X Y _ _ _ _ _

end TwoPolarCharts

theorem two_incoming_Fourier_charts_polefree_disk {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    {s₀:ℂ} (Axis:s₀.re=0):
    ∃δ:ℝ,0<δ∧ball s₀ δ⊆(twoFrequencyCharts a K ha.le hot s₀).incomingDomain:=by
  obtain ⟨p,P,HP⟩:=actual_incoming_Fourier_polefree_disk ha hot K0 (roots ha.le K0.le).1 Axis
  obtain ⟨m,M,HM⟩:=actual_incoming_Fourier_polefree_disk ha hot K0 (roots ha.le K0.le).2 Axis
  refine ⟨min p m,lt_min P M,?_⟩
  intro s S
  obtain ⟨P0,PN,_⟩:=HP s (ball_subset_ball (min_le_left _ _) S)
  obtain ⟨M0,MN,_⟩:=HM s (ball_subset_ball (min_le_right _ _) S)
  exact ⟨P0,M0,PN,MN⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
