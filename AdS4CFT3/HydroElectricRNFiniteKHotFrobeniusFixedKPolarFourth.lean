import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFixedKPhysicalChart
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarCanonicalFourth
/-!
# True fixed-K physical polar fourth jets for arbitrary source amplitude
At any parameter in the fixed nonextremal crossing chart the
actual polar partner is analytic at the physical future tip.
Multiplying by any complex physical amplitude preserves that
germ and yields actual canonical fourth derivatives on [0,1].
-/
noncomputable section
set_option maxHeartbeats 165000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

theorem actual_fixed_polar_scaled_fourth {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) {s:ℂ} (P:s∈fixedKDomain a K c ha.le hot) (g:ℂ):
    let Y:=fun u=>g*fixedPolarY a K c ha.le hot s u
    let D:=fun u=>g*fixedPolarD a K c ha.le hot s u
    RegularFourth a K c s Y D (filledAccel a K c s Y D)
      (masterThird a K c s Y D) (masterFourth a K c s Y D):=by
  dsimp only
  let A:=fixedKChart a K c ha.le hot
  let Y:=fixedPolarY a K c ha.le hot s
  let D:=fixedPolarD a K c ha.le hot s
  have PP:(K,c,s)∈A.domain:=P
  have S:s∈frobDisk a:=PP.1.1
  obtain ⟨C,H⟩:=actual_chart_polar_tip_extension A PP ha K0 Rt
  have R:Regular a K c s Y D:=(actual_fixed_K_polar_partner ha hot K0 Rt P).1
  have C0:AnalyticAt ℝ (fun u=>g*polarLocalTip a K c s u) 1:=analyticAt_const.mul C
  have H0:EqOn (fun u=>g*Y u) (fun u=>g*polarLocalTip a K c s u) (Icc (1-A.r) 1):=by
    intro u U
    have E:Y u=polarLocalTip a K c s u:=H U
    simp only [E]
  exact actual_polar_fourth_from_analytic_tip ha.le hot K0 Rt S (R.scale g) A.rpos A.rlt C0 H0

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
