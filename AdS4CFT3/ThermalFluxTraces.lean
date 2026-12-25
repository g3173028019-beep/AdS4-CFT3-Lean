import AdS4CFT3.ThermalConservation

/-! Independently compute the two ends of the conserved Lorentzian scalar
flux. The horizon result depends on the wave being ingoing; no optical theorem
or field-theory spectral sign convention is assumed. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

lemma area_limit {ι:Type*}{l:Filter ι}{F G:ι→ℂ}{A B:ℂ}(hf:Tendsto F l (𝓝 A))(hg:Tendsto G l (𝓝 B)):
    Tendsto (fun i=>symArea (F i) (G i)) l (𝓝 (symArea A B)):=
  ((Complex.continuous_re.continuousAt.tendsto.comp hf).mul (Complex.continuous_im.continuousAt.tendsto.comp hg)).sub
  ((Complex.continuous_im.continuousAt.tendsto.comp hf).mul (Complex.continuous_re.continuousAt.tendsto.comp hg))

def fluxField (p:ℂ)(q:ℝ)(a b:ℂ)(s u:ℝ):ℂ:=radialWeight p (q:ℂ) u*eulerMode a b s u

def horizonSmooth (q:ℝ)(a b:ℂ)(s u:ℝ):ℂ:=posPower (q:ℂ) u*eulerMode a b s u
def horizonSmoothD (q:ℝ)(a b:ℂ)(s u:ℝ):ℂ:=((q:ℂ)*posPower (q:ℂ) u/(u:ℂ))*eulerMode a b s u+posPower (q:ℂ) u*deriv (eulerMode a b s) u

lemma horizonSmooth_has (q:ℝ){a b:ℂ}{s u:ℝ}(ha:0≤a.re)(hb:0<b.re)(hs:0<s)(hu:0<u):
    HasDerivAt (horizonSmooth q a b s) (horizonSmoothD q a b s u) u:=
  (posPower_deriv (q:ℂ) hu).fun_mul (euler_jets ha hb hs hu).1.differentiableAt.hasDerivAt

lemma strip_has (p:ℂ){a b:ℂ}{s u:ℝ}(ha:0≤a.re)(hb:0<b.re)(hs:0<s)(hu:u∈Ioo 0 1):DifferentiableAt ℝ (stripped p a b s) u:=by
  have U:HasDerivAt (fun u:ℝ=>1-u) (-1) u:=by convert (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u) using 1 <;> first|rfl|norm_num
  exact ((posPower_deriv p (sub_pos.mpr hu.2)).scomp u U).differentiableAt.mul (euler_jets ha hb hs hu.1).1.differentiableAt

/-- Exact boundary expression: the real slow power contributes no imaginary
self-current. All remaining depth factors combine to the true conormal trace. -/
lemma boundary_current_at (p:ℂ){a b:ℂ}{s u:ℝ}(ha:0≤a.re)(hb:0<b.re)(hs:0<s)(hu:u∈Ioo 0 1):
    inwardFlux (fluxField p (betaMinus s) a b s) u=2*(1-u)*symArea (stripped p a b s u) (((u^(1-s):ℝ):ℂ)*deriv (stripped p a b s) u):=by
  let q:=betaMinus s
  let S:=stripped p a b s
  have E:fluxField p q a b s=fun x=>posPower (q:ℂ) x*S x:=by funext x;unfold fluxField radialWeight S stripped;ring
  have H:=((posPower_deriv (q:ℂ) hu.1).fun_mul (strip_has p ha hb hs hu).hasDerivAt).deriv
  have U:posPower (q:ℂ) u=((u^q:ℝ):ℂ):=posPower_real q hu.1
  have Z:symArea (posPower (q:ℂ) u) ((q:ℂ)*posPower (q:ℂ) u/(u:ℂ))=0:=by rw[U];simp [symArea,Complex.div_im,Complex.div_re]
  have N:Complex.normSq (posPower (q:ℂ) u)=(u^q)^2:=by rw[U];simp [Complex.normSq_apply,sq]
  have P:u^(-1/2:ℝ)*(u^q)^2=u^(1-s):=by rw[sq,←Real.rpow_add hu.1,←Real.rpow_add hu.1];congr 1;unfold q betaMinus;ring
  change inwardFlux (fluxField p q a b s) u=2*(1-u)*symArea (S u) (((u^(1-s):ℝ):ℂ)*deriv S u)
  rw[inwardFlux,E,H,area_product,Z,N,area_right_real];unfold fluxWeight;linear_combination (2*(1-u)*symArea (S u) (deriv S u))*P

theorem boundary_current (p:ℂ){a b:ℂ}{s:ℝ}(ha:0≤a.re)(hb:0<b.re)(hs:0<s)(hS:s<1):
    Tendsto (inwardFlux (fluxField p (betaMinus s) a b s)) (𝓝[>]0) (𝓝 (2*s*symArea (sourceDatum a b s) (responseDatum a b s))):=by
  obtain ⟨A,B⟩:=stripped_traces p ha hb hs hS
  have C:ContinuousAt (fun x:ℝ=>2*(1-x)) 0:=by fun_prop
  have L:=(C.continuousWithinAt.tendsto (s:=Ioi 0)).mul (area_limit A B)
  have T:2*(1-(0:ℝ))*symArea (sourceDatum a b s) ((s:ℂ)*responseDatum a b s)=2*s*symArea (sourceDatum a b s) (responseDatum a b s):=by rw[area_right_real];ring
  rw[←T];apply L.congr';filter_upwards[self_mem_nhdsWithin,nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (Iio_mem_nhds zero_lt_one)] with u hu hU;exact (boundary_current_at p ha hb hs ⟨hu,hU⟩).symm

lemma area_phase (z:ℂ)(k:ℝ):symArea z ((I*(k:ℂ))*z)=k*Complex.normSq z:=by simp [symArea,Complex.mul_re,Complex.mul_im,Complex.normSq_apply];ring

/-- The imaginary horizon power has unit modulus at real frequency and gives
a finite inward phase contribution. -/
lemma horizon_current_at_jets (q ω:ℝ){a b:ℂ}{s u:ℝ}(hu:u∈Ioo 0 1)(V:DifferentiableAt ℝ (eulerMode a b s) u):
    inwardFlux (fluxField (horizonExp (ω:ℂ)) q a b s) u=u^(-1/2:ℝ)*(ω*Complex.normSq (horizonSmooth q a b s u)+2*(1-u)*symArea (horizonSmooth q a b s u) (horizonSmoothD q a b s u)):=by
  let p:=horizonExp (ω:ℂ)
  let T:ℝ→ℂ:=fun x=>posPower p (1-x)
  let B:=horizonSmooth q a b s
  have E:fluxField p q a b s=fun x=>T x*B x:=by funext x;unfold fluxField radialWeight T B horizonSmooth;ring
  have D:HasDerivAt (fun t:ℝ=>1-t) (-1) u:=by convert (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u) using 1 <;> first|rfl|norm_num
  have T':HasDerivAt T ((I*((ω/(2*(1-u)):ℝ):ℂ))*T u) u:=by
    apply ((posPower_deriv p (sub_pos.mpr hu.2)).scomp u D).congr_deriv
    dsimp only[T,p,horizonExp,Function.comp_apply];rw[Complex.real_smul];push_cast
    have Q:1-(u:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr hu.2).ne'
    field_simp [Q] <;> ring
  have G:= (T'.fun_mul ((show HasDerivAt (horizonSmooth q a b s) (horizonSmoothD q a b s u) u from (posPower_deriv (q:ℂ) hu.1).fun_mul V.hasDerivAt))).deriv
  have N:Complex.normSq (T u)=1:=by rw[Complex.normSq_eq_norm_sq,show ‖T u‖=(1-u)^p.re from posPower_norm p (sub_pos.mpr hu.2)];simp [p,horizonExp,Complex.mul_re,Complex.div_re]
  change inwardFlux (fluxField p q a b s) u=_
  rw[inwardFlux,E,G,area_product,area_phase,N];unfold fluxWeight;change 2*(1-u)*u^(-1/2:ℝ)*(_*(ω/(2*(1-u))*1)+1*_)=_
  field_simp[(sub_pos.mpr hu.2).ne'] <;> ring

lemma horizon_current_at (q ω:ℝ){a b:ℂ}{s u:ℝ}(ha:0≤a.re)(hb:0<b.re)(hs:0<s)(hu:u∈Ioo 0 1):
    inwardFlux (fluxField (horizonExp (ω:ℂ)) q a b s) u=u^(-1/2:ℝ)*(ω*Complex.normSq (horizonSmooth q a b s u)+2*(1-u)*symArea (horizonSmooth q a b s u) (horizonSmoothD q a b s u)):=
  horizon_current_at_jets q ω hu (euler_jets ha hb hs hu.1).1.differentiableAt

theorem horizon_current_jets (q ω:ℝ){a b:ℂ}{s:ℝ}(J:∀x:ℝ,0<x→DifferentiableAt ℝ (eulerMode a b s) x ∧ DifferentiableAt ℝ (deriv (eulerMode a b s)) x):
    Tendsto (inwardFlux (fluxField (horizonExp (ω:ℂ)) q a b s)) (𝓝[<]1) (𝓝 (ω*Complex.normSq (Complex.betaIntegral (a+(s:ℂ)) b))):=by
  have P:ContinuousAt (posPower (q:ℂ)) 1:=(posPower_deriv _ zero_lt_one).continuousAt
  have F:ContinuousAt (eulerMode a b s) 1:=(J 1 zero_lt_one).1.continuousAt
  have F':ContinuousAt (deriv (eulerMode a b s)) 1:=(J 1 zero_lt_one).2.continuousAt
  have B:ContinuousAt (horizonSmooth q a b s) 1:=P.mul F
  have D:ContinuousAt (horizonSmoothD q a b s) 1:=(((continuousAt_const.mul P).div Complex.continuous_ofReal.continuousAt (by norm_num)).mul F).add (P.mul F')
  have H:ContinuousAt (fun x:ℝ=>x^(-1/2:ℝ)*(ω*Complex.normSq (horizonSmooth q a b s x)+2*(1-x)*symArea (horizonSmooth q a b s x) (horizonSmoothD q a b s x))) 1:=by
    have A:ContinuousAt (fun x=>symArea (horizonSmooth q a b s x) (horizonSmoothD q a b s x)) 1:=area_limit B.tendsto D.tendsto
    exact (Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)).mul ((continuousAt_const.mul (Complex.continuous_normSq.continuousAt.comp B)).add ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).mul A))
  have Y:=H.continuousWithinAt.tendsto (s:=Iio 1)
  change Tendsto _ _ (𝓝 ((1:ℝ)^(-1/2:ℝ)*(ω*Complex.normSq (horizonSmooth q a b s 1)+2*(1-1)*symArea (horizonSmooth q a b s 1) (horizonSmoothD q a b s 1)))) at Y
  simp only[Real.one_rpow,one_mul,sub_self,mul_zero,zero_mul,add_zero,horizonSmooth,posPower_at_one,one_mul,euler_horizon] at Y
  apply Y.congr';filter_upwards[self_mem_nhdsWithin,nhdsWithin_le_nhds (s:=Iio (1:ℝ)) (Ioi_mem_nhds zero_lt_one)] with u hU hu;exact (horizon_current_at_jets q ω ⟨hu,hU⟩ (J u hu).1).symm

theorem horizon_current (q ω:ℝ){a b:ℂ}{s:ℝ}(ha:0≤a.re)(hb:0<b.re)(hs:0<s):
    Tendsto (inwardFlux (fluxField (horizonExp (ω:ℂ)) q a b s)) (𝓝[<]1) (𝓝 (ω*Complex.normSq (Complex.betaIntegral (a+(s:ℂ)) b))):=
  horizon_current_jets q ω (fun x X=>⟨(euler_jets ha hb hs X).1.differentiableAt,(euler_jets ha hb hs X).2.differentiableAt⟩)

#print axioms boundary_current
#print axioms horizon_current
end
end AdS4CFT3.Scalar.Thermal
