import AdS4CFT3.HydroElectricRNFiniteKPolarVolterra
import AdS4CFT3.HydroElectricRNFiniteKIndicialReadout
import AdS4CFT3.HydroElectricRNFiniteKPhysicalRigidity
/-!
# True regular derivative at the polar future horizon

The residual load is rational rather than the axial polynomial.
Only continuity on the physical compact slab is necessary for
the oscillatory tip comparison, so the actual polar mode acquires
the indicial slope V_+(1)H/(3−a+2s) even on the real Fourier axis.
-/
noncomputable section
open Real Set Filter Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open AdS4CFT3.Scalar.Thermal

def polarHorizonSlope (a K c:ℝ) (s H:ℂ):ℂ:=(potential a K c 1:ℂ)*H/((3-a:ℝ)+2*s)

theorem polar_light_slope_horizon {a K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (causal:0≤s.re)
    (A:Jost.Solves 0 1 (w a s) (loadP a K c) (p a) H Y):
    Tendsto (lightSlope a K c s Y) (𝓝[>](0:ℝ)) (𝓝 (polarHorizonSlope a K c s H)):=by
  let G:=patch ha hot K0 rt causal
  let α:ℂ:=(loadP a K c 0*H)/tipDen a s
  let inner0:=Jost.inner 0 1 (w a s) (loadP a K c) Y
  let J:=fun x:ℝ=>inner0 x-w a s x*(x:ℂ)*α
  let e:=fun x:ℝ=>loadP a K c x*Y x-compared a s x*α
  have Z:tipDen a s≠0:=tipDen_nonzero hot causal
  have y0:Y 0=H:=A.horizon zero_le_one
  have y:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 H):=by
    rw [←y0];exact A.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have v:=end_left (load_continuous ha hot K0 rt)
  have E:Tendsto e (𝓝[>](0:ℝ)) (𝓝 0):=by
    have B:=(v.mul y).sub
      ((compared_limit hot s).mul_const α)
    have h:loadP a K c 0*H-tipDen a s*α=0:=by dsimp [α];field_simp [Z] <;>ring
    simpa only [h] using B
  have I:Tendsto inner0 (𝓝[>](0:ℝ)) (𝓝 0):=by
    have h:inner0 0=0:=by simp [inner0,Jost.inner]
    rw [←h];exact (G.inner_continuous A.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have j0:Tendsto J (𝓝[>](0:ℝ)) (𝓝 0):=by
    have B:=Jost.vanishing_weighted_radius G.width G.order
    simpa [J,zero_mul,sub_zero] using I.sub (B.mul_const α)
  have Jd:∀x∈Ioo (0:ℝ) 1,HasDerivAt J (w a s x*e x) x:=by
    intro x X
    apply ((G.inner_jet A.continuous X).fun_sub ((comparison_derivative ha hot ⟨X.1,X.2.le⟩ s).mul_const α)).congr_deriv
    unfold e;ring
  have R:=Jost.oscillatory_remainder_limit G.width G.order G.nonzero Jd j0 E
  have B:Tendsto (fun x:ℝ=>inner0 x/(w a s x*(x:ℂ))) (𝓝[>](0:ℝ)) (𝓝 α):=by
    have Q:=R.add_const α
    rw [zero_add] at Q
    apply Q.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    have m:(x:ℂ)≠0:=ofReal_ne_zero.mpr X.1.ne'
    dsimp [J];field_simp [w_nonzero a s x,m] <;>ring
  have kp:0<tipK a:=sub_pos.mpr hot
  have C:=B.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ((p_tip_normal hot).inv₀ kp.ne'))
  have eq:α*((tipK a)⁻¹:ℝ)=polarHorizonSlope a K c s H:=by
    have k:(tipK a:ℂ)≠0:=ofReal_ne_zero.mpr kp.ne'
    have k2:((tipK a:ℂ)+2*s)≠0:=by
      intro q;have P:=congrArg Complex.re q;simp [Complex.add_re,Complex.mul_re] at P;linarith
    unfold α tipDen polarHorizonSlope loadP tipK at *
    push_cast at *
    field_simp [k,k2,Z] <;>ring
  rw [eq] at C
  apply C.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
  have n:(x:ℂ)≠0:=ofReal_ne_zero.mpr X.1.ne'
  unfold lightSlope inner0
  simp only [Function.comp_def,inv_div,Complex.ofReal_div]
  field_simp [w_nonzero a s x,n,p_nonzero ha hot ⟨X.1,X.2.le⟩] <;>ring


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
