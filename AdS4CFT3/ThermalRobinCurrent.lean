import AdS4CFT3.ThermalRobinOnset

/-! Complex-frequency Lagrange identity for the actual exterior KG
solution. The horizon current now vanishes for Im ω>0, whereas the radial
derivative is a signed, positive-norm density rather than zero. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

lemma area_complex_scalar (w v:ℂ):symArea v (w*v)=w.im*Complex.normSq v:=by
  simp only[symArea,Complex.mul_re,Complex.mul_im,Complex.normSq_apply];ring
def radialDensity (F:ℝ→ℂ)(u:ℝ):ℝ:=u^(-1/2:ℝ)/(u*(1-u))*Complex.normSq (F u)
lemma radialDensity_nonneg (F:ℝ→ℂ){u:ℝ}(H:u∈Ioo 0 1):0≤radialDensity F u:=by
  unfold radialDensity;exact mul_nonneg (div_nonneg (Real.rpow_nonneg H.1.le _) (mul_nonneg H.1.le (sub_nonneg.mpr H.2.le))) (Complex.normSq_nonneg _)
lemma radialDensity_pos (F:ℝ→ℂ){u:ℝ}(H:u∈Ioo 0 1)(N:F u≠0):0<radialDensity F u:=mul_pos (div_pos (Real.rpow_pos_of_pos H.1 _) (mul_pos H.1 (sub_pos.mpr H.2))) (Complex.normSq_pos.mpr N)

lemma complex_ode_area {F:ℝ→ℂ}{u mu lam:ℝ}{ω:ℂ}(H:compactKG ω mu lam F u=0):
    u*(1-u)*symArea (F u) (deriv (deriv F) u)-(1+u)/2*symArea (F u) (deriv F u)+
    (ω.re*ω.im/(2*(1-u)))*Complex.normSq (F u)=0:=by
  let V:=ω^2/Complex.ofReal (4*(1-u))-(lam:ℂ)/4-(mu:ℂ)/Complex.ofReal (4*u)
  have Y:((u*(1-u):ℝ):ℂ)*deriv (deriv F) u-(((1+u)/2:ℝ):ℂ)*deriv F u+V*F u=0:=by unfold V;push_cast;exact H
  have J:=congrArg (symArea (F u)) Y
  rw[area_right_add,area_right_sub,area_right_real,area_right_real,area_complex_scalar,area_zero] at J
  have C:V.im=ω.re*ω.im/(2*(1-u)):=by
    unfold V;rw[show (lam:ℂ)/4=Complex.ofReal (lam/4) by push_cast;rfl,show (mu:ℂ)/Complex.ofReal (4*u)=Complex.ofReal (mu/(4*u)) by push_cast;rfl,show ω^2/Complex.ofReal (4*(1-u))=ω^2*((4*(1-u):ℝ)⁻¹:ℝ) by rw[div_eq_mul_inv,Complex.ofReal_inv]]
    simp only[Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.mul_im,mul_zero,add_zero,Complex.ofReal_re,pow_two,div_eq_mul_inv,mul_inv];norm_num <;> ring
  rwa[C] at J
theorem complex_current_deriv {F:ℝ→ℂ}{u mu lam:ℝ}{ω:ℂ}(H:u∈Ioo 0 1)(F1:DifferentiableAt ℝ F u)(F2:DifferentiableAt ℝ (deriv F) u)(K:compactKG ω mu lam F u=0):
    HasDerivAt (inwardFlux F) (-(ω.re*ω.im)*radialDensity F u) u:=by
  have A:=area_deriv F1.hasDerivAt F2.hasDerivAt;rw[area_self,zero_add] at A
  apply ((fluxWeight_deriv H.1).fun_mul A).congr_deriv
  have E:=complex_ode_area K
  unfold fluxWeight radialDensity;field_simp[H.1.ne',(sub_pos.mpr H.2).ne'] at E ⊢
  linear_combination u^(-(1/2):ℝ)*E

def horizonJBracket (ω:ℂ)(q:ℝ)(a b:ℂ)(s u:ℝ):ℝ:=u^(-1/2:ℝ)*
  (ω.re*Complex.normSq (horizonSmooth q a b s u)+2*(1-u)*symArea (horizonSmooth q a b s u) (horizonSmoothD q a b s u))
lemma horizon_j_nonreal (ω:ℂ)(q:ℝ){a b:ℂ}{s u:ℝ}(A:0≤a.re)(B:0<b.re)(S:0<s)(H:u∈Ioo 0 1):
    inwardFlux (fluxField (horizonExp ω) q a b s) u=
    Complex.normSq (posPower (horizonExp ω) (1-u))*horizonJBracket ω q a b s u:=by
  let p:=horizonExp ω;let T:=fun x:ℝ=>posPower p (1-x)
  have E:fluxField p q a b s=fun x=>T x*horizonSmooth q a b s x:=by funext x;unfold fluxField radialWeight T horizonSmooth;ring
  have D:HasDerivAt (fun t:ℝ=>1-t) (-1) u:=by convert (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u) using 1 <;> first|rfl|norm_num
  let d:=I*ω/Complex.ofReal (2*(1-u))
  have Td:HasDerivAt T (d*T u) u:=by
    apply ((posPower_deriv p (sub_pos.mpr H.2)).scomp u D).congr_deriv
    dsimp only[T,p,d,horizonExp,Function.comp_apply];rw[Complex.real_smul];push_cast
    have Q:1-(u:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr H.2).ne'
    field_simp[Q] <;> ring
  have I:d.im=ω.re/(2*(1-u)):=by
    unfold d;rw[div_eq_mul_inv,←Complex.ofReal_inv];simp only[Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,mul_zero,zero_add,add_zero,div_eq_mul_inv]
  have G:=(Td.fun_mul (horizonSmooth_has q A B S H.1)).deriv
  change inwardFlux (fluxField p q a b s) u=Complex.normSq (T u)*_
  rw[inwardFlux,E,G,area_product,area_complex_scalar,I];unfold fluxWeight horizonJBracket
  field_simp[(sub_pos.mpr H.2).ne'] <;> ring
lemma horizonJ_cont (ω:ℂ)(q:ℝ){a b:ℂ}{s:ℝ}(A:0≤a.re)(B:0<b.re)(S:0<s):ContinuousAt (horizonJBracket ω q a b s) 1:=by
  have P:ContinuousAt (posPower (q:ℂ)) 1:=(posPower_deriv _ zero_lt_one).continuousAt
  have F:ContinuousAt (eulerMode a b s) 1:=(euler_jets A B S zero_lt_one).1.continuousAt
  have DF:ContinuousAt (deriv (eulerMode a b s)) 1:=(euler_jets A B S zero_lt_one).2.continuousAt
  have J:ContinuousAt (horizonSmooth q a b s) 1:=(horizonSmooth_has q A B S zero_lt_one).continuousAt
  have K:ContinuousAt (horizonSmoothD q a b s) 1:=(((continuousAt_const.mul P).div Complex.continuous_ofReal.continuousAt (by norm_num)).mul F).add (P.mul DF)
  exact (Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)).mul ((continuousAt_const.mul (Complex.continuous_normSq.continuousAt.comp J)).add ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).mul (show ContinuousAt (fun u=>symArea (horizonSmooth q a b s u) (horizonSmoothD q a b s u)) 1 from area_limit J.tendsto K.tendsto)))
theorem UHP_horizon_zero {ω:ℂ}(W:0<ω.im)(q:ℝ){a b:ℂ}{s:ℝ}(A:0≤a.re)(B:0<b.re)(S:0<s):
    Tendsto (inwardFlux (fluxField (horizonExp ω) q a b s)) (𝓝[<]1) (𝓝 0):=by
  let p:=horizonExp ω;have P:0<p.re:=by simp [p,horizonExp,Complex.mul_re];linarith
  have C:ContinuousAt (fun u:ℝ=>(1-u)^p.re) 1:=(Real.continuous_rpow_const P.le).continuousAt.comp (f:=fun u:ℝ=>1-u) (continuousAt_const.sub continuousAt_id)
  have L:Tendsto (fun u:ℝ=>Complex.normSq (posPower p (1-u))) (𝓝[<]1) (𝓝 0):=by
    have Q:=C.continuousWithinAt.tendsto (s:=Iio 1);simp only[sub_self,Real.zero_rpow P.ne'] at Q
    apply (by simpa only[zero_pow (by decide:2≠0)] using Q.pow 2 : Tendsto (fun u:ℝ=>((1-u)^p.re)^2) (𝓝[<]1) (𝓝 0)).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu;rw[Complex.normSq_eq_norm_sq,posPower_norm _ (sub_pos.mpr (show u<1 from hu))]
  have H:=L.mul ((horizonJ_cont ω q A B S).continuousWithinAt.tendsto (s:=Iio 1));rw[zero_mul] at H
  apply H.congr';filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (s:=Iio (1:ℝ)) (Ioi_mem_nhds zero_lt_one)] with u hu h0 using (horizon_j_nonreal ω q A B S ⟨h0,hu⟩).symm

#print axioms complex_current_deriv
#print axioms UHP_horizon_zero
end
end AdS4CFT3.Scalar.Thermal
