import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentSourceProjection
import AdS4CFT3.HydroElectricRNFiniteKHotPolarScaledUV
/-!
# Bounded original metric and electric sources for the RN incoherent mode
The EJL invariant source h=K h₀ is realized by a finite original
tt boundary metric perturbation −h₀. Its companion electric
source is −c₊ h₀/(8μ) in the original temporal Maxwell component.
No inverse frequency or inverse momentum occurs in these sources.
The projected charge trace after metric-contact normalization
therefore has a finite diffusive limit, while the energy trace
vanishes in that limit. The result below identifies the exact
physical UV coefficients before taking any hydrodynamic limit.
-/
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open Polar HotAxial
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open Longitudinal

def incoherentMetricRaw (h₀:ℂ):MetricSources:=⟨-h₀,0,0,0⟩
def incoherentElectricRaw (F:PhysicalFamily) (h₀:ℂ):ElectricSources:=
  ⟨-(rootP F.a F.K:ℂ)*h₀/(8*(F.μ:ℂ)),0⟩

lemma incoherent_metricRaw_invariant (F:PhysicalFamily) (s h₀:ℂ):
    F.h (incoherentMetricRaw h₀) s=(F.K:ℂ)*h₀:=by
  unfold PhysicalFamily.h invMetric incoherentMetricRaw
  rw [F.K_eq]
  ring

lemma incoherent_electricRaw_invariant (F:PhysicalFamily) (s h₀:ℂ):
    F.z (incoherentElectricRaw F h₀) s=
      incoherentElectricSource F.a F.K F.μ ((F.K:ℂ)*h₀):=by
  unfold PhysicalFamily.z invElectric incoherentElectricRaw incoherentElectricSource
  rw [F.K_eq]
  ring

theorem actual_hot_incoherent_normal_raw (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight) (h₀:ℂ):
    let M:=incoherentMetricRaw h₀
    let A:=incoherentElectricRaw F h₀
    let N:=F.normal S M A
    let P:=polarMinus (s:=s) F.apos.le F.hot F.Kpos S
    N.tt=(F.K:ℂ)^2*P*h₀/6∧
    hotChargeReadout F M N= -(rootP F.a F.K:ℂ)*(F.K:ℂ)*P*h₀/(8*(F.μ:ℂ)):=by
  dsimp only
  let M:=incoherentMetricRaw h₀
  let A:=incoherentElectricRaw F h₀
  let R:=F.densities S
  let P:=polarMinus (s:=s) F.apos.le F.hot F.Kpos S
  let h:ℂ:=(F.K:ℂ)*h₀
  let z:=incoherentElectricSource F.a F.K F.μ h
  have k0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have n0:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μpos.ne'
  have E:=incoherent_projection_readout F.apos.le F.Kpos F.μpos.ne'
      (polarPlus (s:=s) F.apos.le F.hot F.Kpos S) P h
  have E1:R.energy h z=(F.K:ℂ)*P*h/6:=E.1
  have E2:R.charge h z-(F.a:ℂ)/(2*(F.μ:ℂ)*(F.K:ℂ))*h=
    -(rootP F.a F.K:ℂ)*P*h/(8*(F.μ:ℂ)):=E.2
  constructor
  · change fullEnergy F.a R M (F.h M s) (F.z A s)=_
    rw [incoherent_metricRaw_invariant F s h₀,incoherent_electricRaw_invariant F s h₀]
    change R.energy h z+energyContact F.a M=_
    rw [E1]
    dsimp [energyContact,M,incoherentMetricRaw,h]
    ring
  · unfold hotChargeReadout
    change fullCharge F.a F.K F.μ R M (F.h M s) (F.z A s) -
      (F.a:ℂ)/(F.μ:ℂ)*M.yy+(F.a:ℂ)/(2*(F.μ:ℂ))*M.tt=_
    rw [incoherent_metricRaw_invariant F s h₀,incoherent_electricRaw_invariant F s h₀]
    change R.charge h z+chargeContact F.a F.K F.μ M h -
      (F.a:ℂ)/(F.μ:ℂ)*M.yy+(F.a:ℂ)/(2*(F.μ:ℂ))*M.tt=_
    have T:R.charge h z+chargeContact F.a F.K F.μ M h -
      (F.a:ℂ)/(F.μ:ℂ)*M.yy+(F.a:ℂ)/(2*(F.μ:ℂ))*M.tt=
      R.charge h z-(F.a:ℂ)/(2*(F.μ:ℂ)*(F.K:ℂ))*h:=by
      unfold chargeContact
      ring
    rw [T,E2]
    unfold h
    ring

theorem actual_hot_incoherent_raw_bulk_UV (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight) (h₀:ℂ):
    let M:=incoherentMetricRaw h₀
    let A:=incoherentElectricRaw F h₀
    let P:=polarMinus (s:=s) F.apos.le F.hot F.Kpos S
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd∧
      CoupledUV F.a F.K F.μ s (F.h M s) (F.z A s) M (F.normal S M A) ψ ψd v vd∧
      Tendsto (hotScaledLongDensity F s ψ ψd v vd) (𝓝[>](0:ℝ))
        (𝓝 ((rootP F.a F.K:ℂ)*(F.K:ℂ)*P*h₀/(8*(F.μ:ℂ)))):=by
  dsimp only
  obtain ⟨ψ,ψd,v,vd,L,B⟩:=F.actual_coupled_invariants S
    (incoherentMetricRaw h₀) (incoherentElectricRaw F h₀)
  have U:=(actual_hot_scaled_longitudinal_UV F S L B).2.2
  rw [(actual_hot_incoherent_normal_raw F S h₀).2] at U
  have E: -(-(rootP F.a F.K:ℂ)*(F.K:ℂ)*
      polarMinus (s:=s) F.apos.le F.hot F.Kpos S*h₀/(8*(F.μ:ℂ)))=
      (rootP F.a F.K:ℂ)*(F.K:ℂ)*
      polarMinus (s:=s) F.apos.le F.hot F.Kpos S*h₀/(8*(F.μ:ℂ)):=by ring
  rw [E] at U
  exact ⟨ψ,ψd,v,vd,L,B,U⟩
end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
