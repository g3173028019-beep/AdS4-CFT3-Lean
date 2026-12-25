import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFixedKTwoSourceFields
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusInvariantFourth
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarEFC2
/-!
# Arbitrary six-source true coupled invariant graph at fixed K
Both actual regular fourth polar masters realize the genuine
fixed-K two-source density chart. Their exact inverse mixing
satisfies the original metric/electric source rows, and the
actual original density trace rows including local contacts.
No Re s≥0 premise is required on this finite-K crossing chart.
-/
noncomputable section
set_option maxHeartbeats 175000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def fixedNormalCurve (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources) (s:ℂ):NormalCoefficients:=
  let R:=fixedDensityCurve F.a F.K F.μ F.apos.le F.hot s
  let h:=F.h M s
  let z:=F.z A s
  wardReadout F.a F.q (F.w s) M A
    (fullEnergy F.a R M h z) (fullCharge F.a F.K F.μ R M h z)

theorem actual_fixed_K_coupled_fourth (F:PhysicalFamily) {s:ℂ}
    (P:FixedBothPolarDomain F.a F.K F.apos.le F.hot s)
    (M:MetricSources) (A:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,PhysicalFourth F s ψ ψd v vd∧
      CoupledUV F.a F.K F.μ s (F.h M s) (F.z A s) M (fixedNormalCurve F M A s) ψ ψd v vd:=by
  let c:=rootP F.a F.K
  let e:=rootM F.a F.K
  let h:=F.h M s
  let z:=F.z A s
  let R:=fixedDensityCurve F.a F.K F.μ F.apos.le F.hot s
  let E:=fullEnergy F.a R M h z
  let J:=fullCharge F.a F.K F.μ R M h z
  obtain ⟨Y,D,X,Q,YF,XF,YP,XP,Y0,X0⟩:=actual_fixed_K_two_source_fourth F.apos F.hot F.Kpos F.μpos.ne' P h z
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

theorem actual_fixed_normal_causal (F:PhysicalFamily) {s:ℂ}
    (P:FixedBothPolarDomain F.a F.K F.apos.le F.hot s) (S:s∈closedRight) (M:MetricSources) (A:ElectricSources):
    fixedNormalCurve F M A s=F.normal S M A:=by
  have R:fixedDensityCurve F.a F.K F.μ F.apos.le F.hot s=F.densities S:=
    fixed_density_causal F.apos F.hot F.Kpos P S
  unfold fixedNormalCurve PhysicalFamily.normal
  dsimp only
  rw [R]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
