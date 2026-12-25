import AdS4CFT3.HydroElectricRNDyonicTensorOpticalClock
import AdS4CFT3.ThermalHairJostIndicialExistence
/-!
# Global hot dyonic EF tensor solutions throughout the causal half-plane

The massless thermal Jost theorem applies to the actual RN optical clock,
not an abstract black-brane boundary condition. Its horizon-normalized
Volterra field extends over every exterior slab. Strong C² tensor
equations, continuity of the *first* ingoing radial derivative, and
nonvanishing of the wave all follow. This statement includes z=0 and
the real-frequency axis. The sign flip in the Jost parameter is explicit:
the lab convention is z=iω; its causal condition is Re z≤0.
-/
noncomputable section
open Set Filter Complex Real
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open Flow CompactDC.SpinTwo
open AdS4CFT3.Scalar.Thermal

def jost_background {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):
    Jost.Background h (4*Real.pi*temperature h n b) 0 (black h n b) (fun _=>0) (optical h n b) where
  radius:=hp
  nonextreme:=by positivity
  speed:=fun u U=>(metric_jets (hp.trans U) h n b).1.continuousAt.continuousWithinAt
  positive:=fun _ hr=>lapse_positive hp hot hr
  normal:=hot_normal hp
  potential:=continuousOn_const
  tip:=tendsto_const_nhds
  clock:=fun _ R=>opticalD hp hot R

theorem jost_shell {h n b:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (M:Jost.Master h (-z) (black h n b) (fun _=>0) H):shell h n b z H:=by
  let P:=fun r:ℝ=>((Jost.principal (black h n b) r:ℝ):ℂ)
  intro r hr
  have B0:=(lapse_positive hp hot hr).ne'
  have p0:P r≠0:=Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (hp.trans hr).ne') B0)
  have P':HasDerivAt P (((2*r*black h n b r+r^2*U1 h n b r:ℝ):ℂ)) r:=by
    apply (((hasDerivAt_pow 2 r).fun_mul (metric_jets (hp.trans hr) h n b).1).ofReal_comp).congr_deriv
    push_cast;ring
  have K:=M.kg r hr
  let mom:=Jost.momentum (Jost.principal (black h n b)) H
  have e:deriv H =ᶠ[𝓝 r] fun u:ℝ=>mom u/P u:=by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    have pn:P u≠0:=Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (hp.trans hu).ne') (lapse_positive hp hot hu).ne')
    change deriv H u=P u*deriv H u/P u
    field_simp [pn]
  have HD:DifferentiableAt ℝ (deriv H) r:=(K.differentiableAt.div P'.differentiableAt p0).congr_of_eventuallyEq e
  have derivEq:=((P'.fun_mul HD.hasDerivAt).unique K)
  refine ⟨M.field r hr,HD,?_⟩
  unfold Jost.load at derivEq;unfold ef;dsimp only [P,Jost.principal] at derivEq
  push_cast at derivEq ⊢
  linear_combination (norm:=ring) derivEq

theorem global_ingoing_wave {h n b:ℝ} {z:ℂ} (hp:0<h) (hot:0<temperature h n b) (causal:z.re≤0):
    ∃H:ℝ→ℂ,H h=1 ∧ingoing h H ∧shell h n b z H ∧∃r:ℝ,h<r ∧H r≠0:=by
  let bg:=jost_background hp hot
  have side:0≤(-z).re:=by simpa using neg_nonneg.mpr causal
  obtain ⟨H,E,M⟩:=bg.exists_master_seed side 1
  have D:=E.regular_derivative bg side
  have C:=E.continuous.continuousWithinAt (x:=h) (s:=Ioi h)
  have jet:=hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun r (R:r∈Ioi h)=>(M.field r R).differentiableWithinAt) C self_mem_nhdsWithin D
  refine ⟨H,E.horizon,⟨E.continuous.continuousWithinAt,_,jet,D⟩,jost_shell hp hot M,?_⟩
  have L:Tendsto H (𝓝[>]h) (𝓝 1):=E.horizon ▸ E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hit:∀ᶠr:ℝ in 𝓝[>]h,H r≠0:=L.eventually_ne one_ne_zero
  have right:∀ᶠr:ℝ in 𝓝[>]h,h<r:=self_mem_nhdsWithin
  obtain ⟨r,R,nz⟩:=(right.and hit).exists
  exact ⟨r,R,nz⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
