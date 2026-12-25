import AdS4CFT3.ThermalConformalLimit

/-! The m²L²=−2 alternative quantization, Δ=1: the nonzero complete
holographic response is produced entirely by the null-cone distribution. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology UpperHalfPlane
noncomputable section

lemma future_cone_gate {t v:ℝ}(ht:0<t):0<coneMass t v ↔ 0<t+v ∧ 0<t-v:=by
  rw[coneMass_formula,mul_pos_iff_of_pos_left (Real.exp_pos v),mul_pos_iff_of_pos_left (by norm_num:0<(2:ℝ)),sub_pos,Real.cosh_lt_cosh,abs_of_pos ht,abs_lt];constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
lemma conformal_pref (xi t v:ℝ)(ω:ℂ):conePref 1 xi t v ω=Complex.exp (I*ω*(t:ℂ))*testH xi v:=by
  rw[conePref,Real.rpow_one,Real.exp_neg,Complex.ofReal_inv];field_simp[Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero v)] <;> ring

lemma projected_null_pair {t v:ℝ}(hm:coneMass t v≠0)(xi:ℝ)(ω:ℂ):
    projectedRetarded xi ω Real.pi (t,v)=Complex.ofReal (2*Real.pi)*
    (causalLine (1/2) (retKp xi ω) (v+t)*causalLine (1/2) (retKm xi ω) (t-v)):=by
  by_cases W:0<t+v ∧ 0<t-v
  · have T:0<t:=by linarith [W.1,W.2]
    have P:=coneMass_pos W.1 W.2;unfold projectedRetarded;dsimp only;rw[if_pos T,projectedA_edge,projectedB_edge,profile_real hm,if_pos P]
    have H:=cone_factor W.1 W.2 1 xi ω;rw[show (1:ℝ)-1/2=1/2 by norm_num,conformal_pref] at H
    rw[add_comm v t,←H,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat];ring
  · have Q:causalLine (1/2) (retKp xi ω) (v+t)*causalLine (1/2) (retKm xi ω) (t-v)=0:=by
      rcases not_and_or.mp W with A|B
      · have A':v+t∉Ioi (0:ℝ):=by simpa [add_comm] using A
        rw[causalLine,indicator_of_notMem A',zero_mul]
      · have B':t-v∉Ioi (0:ℝ):=B
        rw[show causalLine (1/2) (retKm xi ω) (t-v)=0 from indicator_of_notMem B' _,mul_zero]
    rw[Q,mul_zero,projectedRetarded];dsimp only;by_cases T:0<t
    · rw[if_pos T,projectedA_edge,projectedB_edge,profile_real hm,if_neg (by exact fun h=>W ((future_cone_gate T).mp h)),Complex.ofReal_zero,mul_zero]
    · rw[if_neg T]

/-- Evaluated independent boundary light-cone transform at the exceptional
dimension; both positive null rays have nonzero Γ responses. -/
theorem conformal_edge_value {ω:ℂ}(hω:0≤ω.im)(xi:ℝ):
    (∫p:ℝ×ℝ,projectedRetarded xi ω Real.pi p ∂volume.prod volume)=(Real.pi:ℂ)*(retLineValue (1/2) (retKp xi ω)*retLineValue (1/2) (retKm xi ω)):=by
  let m:ℝ:=1/2;have hm:0<m:=by norm_num[m]
  have h1:m<1:=by norm_num[m]
  obtain ⟨hp,hq⟩:=ret_args_pos hm hω xi
  let f:=causalLine m (retKp xi ω);let g:=causalLine m (retKm xi ω)
  have F:=causal_line_integrable hp h1;have G:=causal_line_integrable hq h1
  have J:=null_product_integrable (causal_meas m (retKp xi ω)).norm (causal_meas m (retKm xi ω)).norm F.norm G.norm
  have V:Integrable (fun p:ℝ×ℝ=>f (p.2+p.1)*g (p.1-p.2)) (volume.prod volume):=by
    have mf:Measurable f:=causal_meas _ _;have mg:Measurable g:=causal_meas _ _
    apply J.mono' (by apply Measurable.aestronglyMeasurable;fun_prop);filter_upwards with p;rw[norm_mul]
  have C:(∫p:ℝ×ℝ,projectedRetarded xi ω Real.pi p ∂volume.prod volume)=∫p:ℝ×ℝ,Complex.ofReal (2*Real.pi)*(f (p.2+p.1)*g (p.1-p.2)) ∂volume.prod volume:=by
    apply integral_congr_ae;filter_upwards [coneMass_ae_ne] with p h;exact projected_null_pair h xi ω
  rw[C,integral_const_mul,integral_prod _ V]
  have H:=lightcone_integral (causal_meas m (retKp xi ω)) ((causal_meas m (retKm xi ω)).comp measurable_neg) F G.comp_neg
  change (∫t:ℝ,∫v:ℝ,f (v+t)*g (-(v-t)))=(1/2:ℂ)*(∫x:ℝ,f x)*(∫x:ℝ,g (-x)) at H
  simp only[neg_sub,integral_neg_eq_self] at H;dsimp only;rw[H];unfold f g;rw[causal_line_transform hp h1,causal_line_transform hq h1];unfold retLineValue m;push_cast;ring

lemma conformal_unit_norm :signedPositionNorm (-(1/2))=1/(2*Real.pi^2):=by
  have G:=Real.Gamma_add_one (s:=(-(1/2):ℝ)) (by norm_num);rw[show -(1/2:ℝ)+1=1/2 by norm_num,Real.Gamma_one_half_eq] at G
  have R:Real.Gamma (-(1/2):ℝ)= -2*Real.sqrt Real.pi:=by linarith
  have P:Real.pi^(3/2:ℝ)=Real.pi*Real.sqrt Real.pi:=by rw[Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add Real.pi_pos,Real.rpow_one]
  rw[signedPositionNorm,show (3/2:ℝ)+ -(1/2)=1 by norm_num,Real.Gamma_one,R,P];field_simp[Real.pi_ne_zero,(Real.sqrt_pos.mpr Real.pi_pos).ne'];nlinarith[Real.sq_sqrt Real.pi_pos.le]

lemma conformal_prefactor :signedPositionNorm (-(1/2))*Real.pi*Real.Gamma (1/2)^2= -(Real.Gamma (1/2)/Real.Gamma (-(1/2))):=by
  have G:=Real.Gamma_add_one (s:=(-(1/2):ℝ)) (by norm_num);rw[show -(1/2:ℝ)+1=1/2 by norm_num,Real.Gamma_one_half_eq] at G
  have R:Real.Gamma (-(1/2):ℝ)= -2*Real.sqrt Real.pi:=by linarith
  rw[conformal_unit_norm,Real.Gamma_one_half_eq,R,Real.sq_sqrt Real.pi_pos.le];field_simp[Real.pi_ne_zero,(Real.sqrt_pos.mpr Real.pi_pos).ne'] <;> ring

/-- The retarded scalar dictionary at Δ=1, genuinely including the
cone-supported term. It would be incorrectly zero if only the pointwise
timelike commutator had been retained. -/
theorem conformal_retarded_from_strip {ω:ℂ}(hω:0≤ω.im)(xi:ℝ):
    Tendsto (fun σ:ℝ=>Complex.ofReal (signedPositionNorm (-(1/2)))*(∫p:(ℝ×ℝ)×ℝ,regulatedRetarded 1 xi ω σ p ∂(volume.prod volume).prod volume)) (𝓝[<] Real.pi) (𝓝 (-green (-(1/2)) xi ω)):=by
  have H:=(conformal_integrated_edge hω xi).const_mul ((signedPositionNorm (-(1/2)):ℝ):ℂ)
  rw[conformal_edge_value hω] at H
  suffices Z:(signedPositionNorm (-(1/2)):ℂ)*((Real.pi:ℂ)*(retLineValue (1/2) (retKp xi ω)*retLineValue (1/2) (retKm xi ω)))= -green (-(1/2)) xi ω by rw[←Z];exact H
  unfold retLineValue green
  let s:ℝ:= -(1/2);have E:1+s=1/2:=by norm_num[s]
  obtain ⟨A,B⟩:=ret_arg_bulk s xi ω;rw[E] at A B
  rw[A,B,show (1:ℂ)-(((1/2:ℝ)):ℂ)=-(s:ℂ) by norm_num [s]];simp only[add_neg_cancel_right]
  have C:=congrArg Complex.ofReal conformal_prefactor
  simp only[Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_neg,Complex.ofReal_div,←Complex.Gamma_ofReal] at C
  have C':(signedPositionNorm s:ℂ)*(Real.pi:ℂ)*Complex.Gamma (-(s:ℂ))^2= -(Complex.Gamma (-(s:ℂ))/Complex.Gamma (s:ℂ)):=by
    simpa only[s,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,neg_neg] using C
  change (signedPositionNorm s:ℂ)*_= -(Complex.Gamma (-(s:ℂ))/Complex.Gamma (s:ℂ)*(Complex.Gamma (aMode s xi ω+(s:ℂ))*Complex.Gamma (bMode s xi ω+(s:ℂ)))/(Complex.Gamma (aMode s xi ω)*Complex.Gamma (bMode s xi ω)))
  simp only[div_eq_mul_inv,mul_inv] at C' ⊢
  linear_combination (Complex.Gamma (aMode s xi ω+↑s)*Complex.Gamma (bMode s xi ω+↑s)/(Complex.Gamma (aMode s xi ω)*Complex.Gamma (bMode s xi ω)))*C'

#print axioms conformal_retarded_from_strip
end
end AdS4CFT3.Scalar.Thermal
