import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFourierChartNoPole
import AdS4CFT3.HydroElectricRNDensityAnalyticCore
import AdS4CFT3.HydroElectricRNFiniteKPolarLongitudinal
/-!
# Actual arbitrary-frequency two physical root chart and density matrix
For the same physical (a,K,s), each root has its own
genuine analytic radial chart with nonzero Robin source.
The two actual readouts determine the original physical
density matrix. This interface works at arbitrary jointly
admissible nonstatic centers, and is attained simultaneously
on the genuine Fourier neighborhood.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

structure TwoPolarCharts (a K:ℝ) (ha:0≤a) (hot:a<3) where
  plus:CrossingChart a ha hot
  minus:CrossingChart a ha hot

namespace TwoPolarCharts
variable {a K:ℝ} {ha:0≤a} {hot:a<3}

def domain (A:TwoPolarCharts a K ha hot):Set ℂ:={s|
  (K,rootP a K,s)∈A.plus.domain∧(K,rootM a K,s)∈A.minus.domain∧
    chartPolarSource A.plus K (rootP a K) s≠0∧chartPolarSource A.minus K (rootM a K) s≠0}

def densities (A:TwoPolarCharts a K ha hot) (ν:ℝ) (s:ℂ):Readout:=
  AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.response
    (a:ℂ) (K:ℂ) (ν:ℂ) (rootP a K:ℂ) (rootM a K:ℂ)
    (-chartPolarResponse A.plus K (rootP a K) s)
    (-chartPolarResponse A.minus K (rootM a K) s)

theorem density_causal (A:TwoPolarCharts a K ha hot) (Ha:0<a) (K0:0<K) {s:ℂ}
    (P:s∈A.domain) (S:s∈closedRight) (ν:ℝ):
    A.densities ν s=Polar.densityResponse ha hot K0 S ν:=by
  unfold densities Polar.densityResponse
  rw [actual_chart_causal_response Ha hot K0 (roots ha K0.le).1 A.plus P.1 S P.2.2.1,
    actual_chart_causal_response Ha hot K0 (roots ha K0.le).2 A.minus P.2.1 S P.2.2.2]
  simp only [Polar.response,neg_neg];rfl

theorem density_analytic (A:TwoPolarCharts a K ha hot) {s:ℂ} (P:s∈A.domain) (ν:ℝ):
    AnalyticAt ℂ (fun z=>(A.densities ν z).energyMetric) s∧
    AnalyticAt ℂ (fun z=>(A.densities ν z).energyElectric) s∧
    AnalyticAt ℂ (fun z=>(A.densities ν z).densityMetric) s∧
    AnalyticAt ℂ (fun z=>(A.densities ν z).densityElectric) s:=by
  obtain ⟨UP,VP⟩:=chart_polar_analytic_coefficients A.plus P.1
  obtain ⟨UM,VM⟩:=chart_polar_analytic_coefficients A.minus P.2.1
  have X:AnalyticAt ℂ (fun z=>-chartPolarResponse A.plus K (rootP a K) z) s:=(VP.neg.div UP P.2.2.1).neg
  have Y:AnalyticAt ℂ (fun z=>-chartPolarResponse A.minus K (rootM a K) z) s:=(VM.neg.div UM P.2.2.2).neg
  exact density_trace_analytic X Y _ _ _ _ _

end TwoPolarCharts

def twoFrequencyCharts (a K:ℝ) (ha:0≤a) (hot:a<3) (s₀:ℂ):TwoPolarCharts a K ha hot:=
  ⟨frequencyChart a K (rootP a K) ha hot s₀,frequencyChart a K (rootM a K) ha hot s₀⟩

theorem two_Fourier_charts_polefree_disk {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    {s₀:ℂ} (S:s₀∈frobOpenDisk a) (Axis:s₀.re=0):
    ∃δ:ℝ,0<δ∧ball s₀ δ⊆(twoFrequencyCharts a K ha.le hot s₀).domain:=by
  obtain ⟨p,P,HP⟩:=actual_chart_Fourier_polefree_disk ha hot K0 (roots ha.le K0.le).1 S Axis
  obtain ⟨m,M,HM⟩:=actual_chart_Fourier_polefree_disk ha hot K0 (roots ha.le K0.le).2 S Axis
  refine ⟨min p m,lt_min P M,?_⟩
  intro s S
  obtain ⟨P0,PN,_⟩:=HP s (ball_subset_ball (min_le_left _ _) S)
  obtain ⟨M0,MN,_⟩:=HM s (ball_subset_ball (min_le_right _ _) S)
  exact ⟨P0,M0,PN,MN⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
