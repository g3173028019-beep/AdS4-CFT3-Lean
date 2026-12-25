import AdS4CFT3.HydroElectricRNDyonicRadialDoubletSystem
/-! ## Local analytic inverse of the actual coupled horizon kernel -/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd
theorem InverseData.systemA (d:InverseData):AnalyticAt ℂ d.system 0:=by
  let P:ℂ→L[ℂ]EPair:=ContinuousLinearMap.toSpanSingleton ℂ d.Tη
  let Q:ℂ→L[ℂ]EPair:=ContinuousLinearMap.toSpanSingleton ℂ d.Tz
  let M:Param→L[ℂ]EPair:=P.comp (ContinuousLinearMap.fst ℂ ℂ ℂ)
  let N:Param→L[ℂ]EPair:=Q.comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have pa:AnalyticAt ℂ M (0:Param):=ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=Param) (F:=EPair) M 0
  have qa:AnalyticAt ℂ N (0:Param):=ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=Param) (F:=EPair) N 0
  have one:AnalyticAt ℂ (fun _:Param=>(1:EPair)) 0:=analyticAt_const
  have base:AnalyticAt ℂ (fun _:Param=>d.T0) 0:=analyticAt_const
  change AnalyticAt ℂ (fun p:Param=>(1:EPair)-(d.T0+M p+N p)) 0
  exact one.fun_sub ((base.fun_add pa).fun_add qa)
theorem InverseData.rhsA (d:InverseData):AnalyticAt ℂ d.rhs 0:=
  ((((analyticAt_const.fun_mul analyticAt_fst).neg).fun_smul analyticAt_const).fun_sub
    ((analyticAt_const.fun_mul analyticAt_snd).fun_smul analyticAt_const)).prod analyticAt_const

theorem InverseData.analytic (d:InverseData):AnalyticAt ℂ d.sol 0:=by
  have inv:AnalyticAt ℂ Ring.inverse (d.system 0):=by
    exact analyticAt_inverse (𝕜:=ℂ) (A:=EPair) d.centralUnit.unit
  have a:=inv.comp d.systemA
  have ap:AnalyticAt ℂ (fun x:EPair × Pair=>x.1 x.2) (Ring.inverse (d.system 0),d.rhs 0):=
    ContinuousLinearMap.analyticAt_bilinear (𝕜:=ℂ) (E:=EPair) (F:=Pair) (G:=Pair)
      (ContinuousLinearMap.id ℂ EPair) (Ring.inverse (d.system 0),d.rhs 0)
  exact ap.comp (f:=fun p=>(Ring.inverse (d.system p),d.rhs p)) (x:=0) (a.prod d.rhsA)

theorem InverseData.isUnique (d:InverseData):∀ᶠp in 𝓝 (0:Param),∀q:Pair,
    d.system p q=d.rhs p ↔ q=d.sol p:=by
  have op:IsOpen {F:EPair|IsUnit F}:=Units.isOpen (R:=EPair)
  have mem:∀ᶠp in 𝓝 (0:Param),IsUnit (d.system p):=
    d.systemA.continuousAt.tendsto.eventually (op.mem_nhds d.centralUnit)
  filter_upwards [mem] with p nz q
  change IsUnit (d.system p) at nz
  constructor
  · intro h;unfold InverseData.sol;rw [←h]
    change q=(Ring.inverse (d.system p)*d.system p) q
    rw [Ring.inverse_mul_cancel _ nz];rfl
  · rintro rfl;change (d.system p*Ring.inverse (d.system p)) (d.rhs p)=_
    rw [Ring.mul_inverse_cancel _ nz];rfl

theorem InverseData.central (d:InverseData):d.sol 0=(0,d.H coordinate):=by
  have e:=d.isUnique.self_of_nhds (0,d.H coordinate)
  apply (e.mp ?_).symm
  rw [d.system_zero]
  apply Prod.ext
  · apply ContinuousMap.ext;intro u
    change (0:ℂ)-0= -(5/12*0)*(d.H 1) u-2*0*(d.H d.β) u;ring
  · change d.H coordinate-d.B 0=d.H coordinate;simp

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd
