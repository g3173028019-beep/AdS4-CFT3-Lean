import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripCanonicalFourth
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusChartPolarFourth
/-! The actual incoming source-scaled polar solution has canonical fourth jets on Re s>−κ/4, including every finite Fourier frequency. -/
noncomputable section
set_option maxHeartbeats 165000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem actual_incoming_polar_scaled_fourth {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) (A:CrossingChart a ha.le hot) {s:ℂ} (P:s∈A.incomingDomain K c) (g:ℂ):
    let Y:=fun u=>g*chartPolarY A K c s u
    let D:=fun u=>g*chartPolarD A K c s u
    RegularFourth a K c s Y D (filledAccel a K c s Y D)
      (masterThird a K c s Y D) (masterFourth a K c s Y D):=by
  dsimp only
  let Y:=chartPolarY A K c s
  let D:=chartPolarD A K c s
  have PP:s∈A.incomingDomain K c:=P
  have S:s∈incomingHalfStrip a:=incoming_open_mem P.2.1
  obtain ⟨C,H⟩:=actual_incoming_polar_tip_extension A (p:=(K,c,s)) PP ha K0 Rt
  have R:Regular a K c s Y D:=(actual_incoming_polar_partner ha hot K0 Rt A P).1
  have C0:AnalyticAt ℝ (fun u=>g*polarLocalTip a K c s u) 1:=analyticAt_const.mul C
  have H0:EqOn (fun u=>g*Y u) (fun u=>g*polarLocalTip a K c s u) (Icc (1-A.r) 1):=by
    intro u U
    have E:Y u=polarLocalTip a K c s u:=H U
    simp only [E]
  exact actual_incoming_polar_fourth_from_analytic_tip ha.le hot K0 Rt S (R.scale g) A.rpos A.rlt C0 H0

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
