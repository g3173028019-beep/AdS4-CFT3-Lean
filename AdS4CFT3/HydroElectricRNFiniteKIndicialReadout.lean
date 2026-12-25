import AdS4CFT3.HydroElectricRNFiniteKVolterraPatch
import AdS4CFT3.ThermalHairJostOscillatoryTip
/-!
# Recovery of the physical EF horizon derivative from the actual solution

The compact Volterra solution initially provides only a continuous
field. Recover the regular derivative by subtracting the leading
comparison current w(x) x α. The remainder estimate uses the order
of |w|, so the limiting derivative is justified even for undamped
oscillatory horizon phase. No initial derivative has been imposed.
-/
noncomputable section
open Real Set Filter Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability
open AdS4CFT3.Scalar.Thermal

def tipK (a:ℝ):ℝ:=3-a
def compared (a:ℝ) (s:ℂ) (x:ℝ):ℂ:=1+2*s*(x:ℂ)/(p a x:ℂ)
def tipDen (a:ℝ) (s:ℂ):ℂ:=1+2*s/(tipK a:ℂ)

lemma p_tip_normal {a:ℝ} (hot:a<3):
    Tendsto (fun x:ℝ=>p a x/x) (𝓝[>](0:ℝ)) (𝓝 (tipK a)):=by
  have G:ContinuousAt (fun x:ℝ=>g a (1-x)) 0:=by unfold g;fun_prop
  have z:g a (1-0)=tipK a:=by unfold g tipK;ring
  have B:=G.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  rw [z] at B
  apply B.congr'
  filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
  rw [p_factor];field_simp [X.ne']

lemma tipDen_nonzero {a:ℝ} {s:ℂ} (hot:a<3) (causal:0≤s.re):
    tipDen a s≠0:=by
  have k0:0<tipK a:=sub_pos.mpr hot
  have k:(tipK a:ℂ)≠0:=ofReal_ne_zero.mpr k0.ne'
  intro e
  unfold tipDen at e
  field_simp [k] at e
  have t:=congrArg Complex.re e
  simp [Complex.add_re,Complex.mul_re] at t
  linarith

lemma compared_limit {a:ℝ} (hot:a<3) (s:ℂ):
    Tendsto (compared a s) (𝓝[>](0:ℝ)) (𝓝 (tipDen a s)):=by
  have k0:0<tipK a:=sub_pos.mpr hot
  have T:=(Complex.continuous_ofReal.continuousAt.tendsto.comp ((p_tip_normal hot).inv₀ k0.ne')).const_mul (2*s)
  have C:=T.const_add 1
  apply (show Tendsto _ _ (𝓝 (tipDen a s)) from by simpa [tipDen,div_eq_mul_inv] using C).congr'
  filter_upwards with x
  unfold compared;ring

lemma comparison_derivative {a x:ℝ} (ha:0≤a) (hot:a<3) (X:x∈Ioc 0 1) (s:ℂ):
    HasDerivAt (fun x:ℝ=>w a s x*(x:ℂ)) (w a s x*compared a s x) x:=by
  apply ((weightD ha hot X s).fun_mul (hasDerivAt_id' x).ofReal_comp).congr_deriv
  unfold compared;push_cast;ring

theorem light_slope_horizon {a K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (causal:0≤s.re)
    (A:Jost.Solves 0 1 (w a s) (load a K c) (p a) H Y):
    Tendsto (lightSlope a K c s Y) (𝓝[>](0:ℝ)) (𝓝 (horizonSlope a K c s H)):=by
  let G:=global_patch (K:=K) (c:=c) ha hot causal
  let α:ℂ:=(load a K c 0*H)/tipDen a s
  let K0:=Jost.inner 0 1 (w a s) (load a K c) Y
  let J:=fun x:ℝ=>K0 x-w a s x*(x:ℂ)*α
  let e:=fun x:ℝ=>load a K c x*Y x-compared a s x*α
  have Z:tipDen a s≠0:=tipDen_nonzero hot causal
  have y0:Y 0=H:=A.horizon zero_le_one
  have y:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 H):=by
    rw [←y0];exact A.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have v:Continuous (load a K c):=by unfold load V;fun_prop
  have E:Tendsto e (𝓝[>](0:ℝ)) (𝓝 0):=by
    have B:=((v.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).mul y).sub
      ((compared_limit hot s).mul_const α)
    have h:load a K c 0*H-tipDen a s*α=0:=by dsimp [α];field_simp [Z] <;>ring
    simpa only [h] using B
  have I:Tendsto K0 (𝓝[>](0:ℝ)) (𝓝 0):=by
    have h:K0 0=0:=by simp [K0,Jost.inner]
    rw [←h];exact (G.inner_continuous A.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have j0:Tendsto J (𝓝[>](0:ℝ)) (𝓝 0):=by
    have B:=Jost.vanishing_weighted_radius G.width G.order
    simpa [J,zero_mul,sub_zero] using I.sub (B.mul_const α)
  have Jd:∀x∈Ioo (0:ℝ) 1,HasDerivAt J (w a s x*e x) x:=by
    intro x X
    apply ((G.inner_jet A.continuous X).fun_sub ((comparison_derivative ha hot ⟨X.1,X.2.le⟩ s).mul_const α)).congr_deriv
    unfold e;ring
  have R:=Jost.oscillatory_remainder_limit G.width G.order G.nonzero Jd j0 E
  have B:Tendsto (fun x:ℝ=>K0 x/(w a s x*(x:ℂ))) (𝓝[>](0:ℝ)) (𝓝 α):=by
    have Q:=R.add_const α
    rw [zero_add] at Q
    apply Q.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    have m:(x:ℂ)≠0:=ofReal_ne_zero.mpr X.1.ne'
    dsimp [J];field_simp [w_nonzero a s x,m] <;>ring
  have kp:0<tipK a:=sub_pos.mpr hot
  have C:=B.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ((p_tip_normal hot).inv₀ kp.ne'))
  have eq:α*((tipK a)⁻¹:ℝ)=horizonSlope a K c s H:=by
    have k:(tipK a:ℂ)≠0:=ofReal_ne_zero.mpr kp.ne'
    have k2:((tipK a:ℂ)+2*s)≠0:=by
      intro q;have P:=congrArg Complex.re q;simp [Complex.add_re,Complex.mul_re] at P;linarith
    unfold α tipDen horizonSlope load tipK at *
    push_cast at *
    field_simp [k,k2,Z] <;>ring
  rw [eq] at C
  apply C.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
  have n:(x:ℂ)≠0:=ofReal_ne_zero.mpr X.1.ne'
  unfold lightSlope K0
  simp only [Function.comp_def,inv_div,Complex.ofReal_div]
  field_simp [w_nonzero a s x,n,p_nonzero ha hot ⟨X.1,X.2.le⟩] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability
