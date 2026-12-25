import AdS4CFT3.ThermalHairSchwarzPolarGeometry
import AdS4CFT3.ThermalHairPolarSpectralTwoEinsteinColumns

/-!
# Concrete Schwarzschild–AdS geometry for the compact stress response pencil

Build the actual spectral ray chart at any ordinary matching radius.
The positivity of Z=2r+μ/r² includes negative black-hole mass, not
only positive-mass saddles. The true r-weighted asymptotic rates, scalar
mass −9/4, constant lapse, and geometric density are checked explicitly,
so that none of them needs to be posited as an independent UV input.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
open Set Filter Complex Window FiniteTransfer
open scoped Topology

theorem drift_positive {R r : ℝ} (rp : 0<R) (hot : 1<3*R^2) (er : R≤r) :
    0<drift R r :=by
  have rr:=rp.trans_le er
  have k:r^2*drift R r=2*(r^3-R^3)+R*(3*R^2-1):=by dsimp [drift,mass];field_simp [rr.ne'] <;> ring
  apply pos_of_mul_pos_right (a:=r^2) _ (sq_nonneg _)
  rw [k];exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_pow_left₀ rp.le er 3))) (mul_pos rp (sub_pos.mpr hot))

def trueRay {R a : ℝ} (rp : 0<R) (hot : 1<3*R^2) (ra : R<a) : RayGeometry a :=by
  let x: C(Ici a,ℂ):=⟨fun t=>(t.val:ℂ),Complex.continuous_ofReal.comp continuous_subtypeVal⟩
  have xn (t : Ici a) : x t≠0:=Complex.ofReal_ne_zero.mpr ((rp.trans ra).trans_le t.2).ne'
  let s:C(Ici a,ℂ):=⟨fun t=>x t^2-1-(mass R:ℂ)/x t,(x.continuous.pow 2|>.sub continuous_const).sub (continuous_const.div x.continuous xn)⟩
  let Z:C(Ici a,ℂ):=⟨fun t=>2*x t+(mass R:ℂ)/(x t)^2,(continuous_const.mul x.continuous).add (continuous_const.div (x.continuous.pow 2) (fun t=>pow_ne_zero _ (xn t)))⟩
  refine ⟨ContinuousMap.const _ 1,s,Z,ContinuousMap.const _ 0,ContinuousMap.const _ 0,ContinuousMap.const _ (-(9/4:ℂ)),rp.trans ra,?_,?_⟩
  · intro t;change (t.val:ℂ)^2-1-(mass R:ℂ)/(t.val:ℂ)≠0
    exact_mod_cast (physical_speed rp hot (ra.trans_le t.2)).ne'
  · intro t;change 2*(t.val:ℂ)+(mass R:ℂ)/(t.val:ℂ)^2≠0
    exact_mod_cast (drift_positive rp hot (ra.le.trans t.2)).ne'

def exactExterior {R a : ℝ} (rp : 0<R) (hot : 1<3*R^2) (ra : R<a) (g : ℝ) :
    RealExterior a (fun _=>1) (f R) (drift R) (fun _=>0) (fun _=>0) g where
  chart:=trueRay rp hot ra
  realRows:=by
    intro t;dsimp [trueRay,f,drift,quarticPrime,quarticHessian];push_cast;simp

theorem physical_density {R a : ℝ} (rp : 0<R) (hot : 1<3*R^2) (ra : R<a) (γ : ℝ) :
    ArealDensity a γ (fun _=>1) (f R) (drift R) (fun _=>0) :=by
  have G:=physical_profile (lam:=0) rp hot le_rfl
  refine ⟨fun _ _=>zero_lt_one,fun r e=>G.speed r (ra.trans e),fun _ _=>differentiableAt_const _,fun r e=>(G.metricJet r (ra.trans e)).differentiableAt,?_,?_⟩
  · intro r e;rw [(G.metricJet r (ra.trans e)).deriv];simp
  · intro r e;simp

theorem physical_rates (R : ℝ) :
    GeometricRates (fun _=>1) (f R) (drift R) (fun _=>0) (fun _=>0) :=by
  have k:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  refine ⟨by simpa using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop)),?_,?_,by simp,by simp⟩
  · apply (show Tendsto (fun r : ℝ=> -r⁻¹-mass R*(r⁻¹)^2) atTop (𝓝 0) by simpa using k.neg.sub ((k.pow 2).const_mul (mass R))).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r er;dsimp [f];field_simp [er] <;> ring
  · apply (show Tendsto (fun r : ℝ=>mass R*(r⁻¹)^2) atTop (𝓝 0) by simpa using (k.pow 2).const_mul (mass R)).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r er;dsimp [drift];field_simp [er] <;> ring

#print axioms exactExterior
#print axioms physical_rates
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
