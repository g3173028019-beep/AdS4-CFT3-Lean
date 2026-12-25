import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusChartPolarPhysical
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarTipAnalytic
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarCanonicalFourth
/-! The actual arbitrary physical analytic chart yields the
true polar fourth radial graph for any complex source amplitude,
including an arbitrary nonstatic Fourier center. -/
noncomputable section
set_option maxHeartbeats 145000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

theorem actual_chart_polar_scaled_fourth {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) (A:CrossingChart a ha.le hot) {s:ℂ} (P:(K,c,s)∈A.domain) (g:ℂ):
    let Y:=fun u=>g*chartPolarY A K c s u
    let D:=fun u=>g*chartPolarD A K c s u
    RegularFourth a K c s Y D (filledAccel a K c s Y D)
      (masterThird a K c s Y D) (masterFourth a K c s Y D):=by
  dsimp only
  let Y:=chartPolarY A K c s
  let D:=chartPolarD A K c s
  have PP:(K,c,s)∈A.domain:=P
  have S:s∈frobDisk a:=P.1.1
  obtain ⟨C,H⟩:=actual_chart_polar_tip_extension A PP ha K0 Rt
  have R:Regular a K c s Y D:=(actual_chart_polar_partner ha hot K0 Rt A P).1
  have C0:AnalyticAt ℝ (fun u=>g*polarLocalTip a K c s u) 1:=analyticAt_const.mul C
  have H0:EqOn (fun u=>g*Y u) (fun u=>g*polarLocalTip a K c s u) (Icc (1-A.r) 1):=by
    intro u U
    have E:Y u=polarLocalTip a K c s u:=H U
    simp only [E]
  exact actual_polar_fourth_from_analytic_tip ha.le hot K0 Rt S (R.scale g) A.rpos A.rlt C0 H0

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
