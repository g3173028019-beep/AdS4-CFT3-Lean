import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusTwoChartSourceFields
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusInvariantFourth
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarEFC2
/-! # True coupled original graph on both genuine physical charts
Arbitrary six actual original source coordinates and both
normal trace values are reconstructed from actual chart
solutions with genuine canonical fourth jets. -/
noncomputable section
set_option maxHeartbeats 175000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def twoChartNormalCurve (F:PhysicalFamily) (C:TwoPolarCharts F.a F.K F.apos.le F.hot) (M:MetricSources) (A:ElectricSources) (s:ℂ):NormalCoefficients:=
  let R:=C.densities F.μ s
  let h:=F.h M s
  let z:=F.z A s
  wardReadout F.a F.q (F.w s) M A
    (fullEnergy F.a R M h z) (fullCharge F.a F.K F.μ R M h z)

theorem actual_two_chart_coupled_fourth (F:PhysicalFamily) (C:TwoPolarCharts F.a F.K F.apos.le F.hot) {s:ℂ}
    (P:s∈C.domain)
    (M:MetricSources) (A:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,PhysicalFourth F s ψ ψd v vd∧
      CoupledUV F.a F.K F.μ s (F.h M s) (F.z A s) M (twoChartNormalCurve F C M A s) ψ ψd v vd:=by
  let c:=rootP F.a F.K
  let e:=rootM F.a F.K
  let h:=F.h M s
  let z:=F.z A s
  let R:=C.densities F.μ s
  let E:=fullEnergy F.a R M h z
  let J:=fullCharge F.a F.K F.μ R M h z
  obtain ⟨Y,D,X,Q,YF,XF,YP,XP,Y0,X0⟩:=actual_two_chart_source_fourth F.apos F.hot F.Kpos F.μpos.ne' C P h z
  have ce:c≠e:=(roots_order F.apos.le F.Kpos.le).2.2.ne'
  have sum:=root_sum F.a F.K
  have prod:=root_product F.apos.le F.Kpos.le
  have H:=source_rows_coupled F.Kpos.ne' ce sum prod YP XP
  obtain ⟨PE,ME⟩:=full_traces_contact F.apos.le F.Kpos F.μpos.ne' M h (R.energy h z) (R.charge h z)
  have YT:Y 0=fullTrace F.a F.K F.μ c M E J:=Y0.trans PE.symm
  have XT:X 0=fullTrace F.a F.K F.μ e M E J:=X0.trans ME.symm
  have T:=invariant_uv_traces F.Kpos.ne' ce sum prod M E J YT XT
  have Φ:=actual_continued_invariant_fourth F.apos.le F.Kpos YF XF
  exact ⟨_,_,_,_,Φ,⟨H.1,H.2,T.1,T.2⟩⟩

theorem actual_two_chart_normal_causal (F:PhysicalFamily) (C:TwoPolarCharts F.a F.K F.apos.le F.hot) {s:ℂ}
    (P:s∈C.domain) (S:s∈closedRight) (M:MetricSources) (A:ElectricSources):
    twoChartNormalCurve F C M A s=F.normal S M A:=by
  have R:C.densities F.μ s=F.densities S:=
    C.density_causal F.apos F.Kpos P S F.μ
  unfold twoChartNormalCurve PhysicalFamily.normal
  dsimp only
  rw [R]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
