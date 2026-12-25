import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusNormalizedSourceFourth
/-!
# Complete original physical BVP on the normalized global matrix domain

All six independent original physical metric/electric source
coordinates have actual fourth-jet coupled reconstruction
throughout the half-strip whenever neither true normalized
Robin source vanishes. The existing exact original component
solution and closed EF Einstein/Maxwell reconstruction therefore
apply even at the special Darboux frequency, when it is not a
true physical pole.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def normalizedNormalCurve (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources) (s:ℂ):NormalCoefficients:=
  let R:=normalizedDensities F.a F.K F.μ F.apos.le F.hot s
  let h:=F.h M s
  let z:=F.z A s
  wardReadout F.a F.q (F.w s) M A
    (fullEnergy F.a R M h z) (fullCharge F.a F.K F.μ R M h z)

theorem actual_normalized_coupled_fourth (F:PhysicalFamily) {s:ℂ}
    (P:s∈normalizedMatrixDomain F.a F.K F.apos.le F.hot) (M:MetricSources) (A:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,PhysicalFourth F s ψ ψd v vd∧
      CoupledUV F.a F.K F.μ s (F.h M s) (F.z A s) M (normalizedNormalCurve F M A s) ψ ψd v vd:=by
  let c:=rootP F.a F.K
  let e:=rootM F.a F.K
  let h:=F.h M s
  let z:=F.z A s
  let R:=normalizedDensities F.a F.K F.μ F.apos.le F.hot s
  let E:=fullEnergy F.a R M h z
  let J:=fullCharge F.a F.K F.μ R M h z
  obtain ⟨Y,D,X,Q,YF,XF,YP,XP,Y0,X0⟩:=actual_normalized_two_source_fourth F.apos F.hot F.Kpos F.μpos.ne' P h z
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

theorem actual_normalized_full_driven (F:PhysicalFamily) {s:ℂ}
    (P:s∈normalizedMatrixDomain F.a F.K F.apos.le F.hot) (M:MetricSources) (A:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,ContinuedDrivenEF F s M A (normalizedNormalCurve F M A s) ψ ψd v vd:=by
  obtain ⟨ψ,ψd,v,vd,R,B⟩:=actual_normalized_coupled_fourth F P M A
  exact ⟨ψ,ψd,v,vd,continued_driven_full_EF F M A R B⟩

theorem actual_normalized_normal_causal (F:PhysicalFamily) {s:ℂ}
    (S:s∈closedRight) (M:MetricSources) (A:ElectricSources):
    normalizedNormalCurve F M A s=F.normal S M A:=by
  have R:normalizedDensities F.a F.K F.μ F.apos.le F.hot s=F.densities S:=
    normalized_density_causal F.apos F.hot F.Kpos S F.μ
  unfold normalizedNormalCurve PhysicalFamily.normal
  dsimp only
  rw [R]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
