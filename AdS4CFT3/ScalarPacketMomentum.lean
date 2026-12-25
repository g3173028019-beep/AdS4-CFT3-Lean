import AdS4CFT3.ScalarProfileSlope

/-! Actual regulated canonical momenta, including the counterterm derivative;
the packet continuum is differentiated before the boundary limit. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter Polynomial
open scoped Topology
noncomputable section

def packetCounterField (s:ℝ)(n:ℕ)(A:E3→ℝ)(z:ℝ):=z^(3-(3/2+(s+n)))*packetLocalPolynomial s n A z
def packetCanonicalMomentum (s:ℝ)(n:ℕ)(g θ:E3→ℝ)(x:E3)(z:ℝ):=
  subtractedRadialResponse (3/2+(s+n)) (sourcedField (3/2+(s+n)) (fourierPacket g θ) x) z -
  subtractedRadialResponse (3/2+(s+n)) (packetCounterField s n (spectralAmplitude g θ x)) z

private theorem local_derivative {s z:ℝ}(hs:0<s)(hz:0<z)(n:ℕ){A:E3→ℝ}
    (hA:Measurable A)(hi:Integrable A)(hw:HasSpectralMoment A (s+n+1)) :
    Integrable (fun ξ:E3=>A ξ*(-(counterPolynomial s n).eval (physicalFrequencySq ξ*z^2)/(s+n))*(physicalFrequencySq ξ*(2*z))) ∧
    HasDerivAt (packetLocalPolynomial s (n+1) A)
      (∫ξ:E3,A ξ*(-(counterPolynomial s n).eval (physicalFrequencySq ξ*z^2)/(s+n))*(physicalFrequencySq ξ*(2*z))) z := by
  let a:=s+n;let B:=max 1 ((z+1)^2)
  have ha:0<a:=by dsimp[a];positivity
  have hB:0≤B:=by dsimp[B];exact zero_le_one.trans (le_max_left ..)
  let F:=fun (u:ℝ)(ξ:E3)=>A ξ*(counterPolynomial s (n+1)).eval (physicalFrequencySq ξ*u^2)
  let D:=fun (u:ℝ)(ξ:E3)=> A ξ*(-(counterPolynomial s n).eval (physicalFrequencySq ξ*u^2)/a)*(physicalFrequencySq ξ*(2*u))
  obtain ⟨C,hC,hpoly⟩:=counterPolynomial_evaluation_bound s n
  let K:=(2*(z+1)/a)*(C*B^n)
  have hbound (u w:ℝ)(hl:0<u)(hu:u<z+1)(hp:0<w):
      |-(counterPolynomial s n).eval (w*u^2)/a| *(w*(2*u)) ≤ (1+w^(a+1))*K := by
    have hP: |(counterPolynomial s n).eval (w*u^2)|≤C*((max 1 w)^n*B^n) := by
      apply (hpoly _ (mul_nonneg hp.le (sq_nonneg _))).trans
      apply mul_le_mul_of_nonneg_left _ hC;rw [←mul_pow]
      apply pow_le_pow_left₀ (zero_le_one.trans (le_max_left ..));apply (max_product_bound hp.le (sq_nonneg u)).trans
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (le_max_left ..))
      exact max_le_max le_rfl (sq_le_sq' (by linarith) hu.le)
    have hws : w*(max 1 w)^n ≤ (max 1 w)^(n+1) := by
      rw [pow_succ,mul_comm w];gcongr;exact le_max_right .. 
    have hwm := max_pow_moment hp.le (n+1) (show ((n+1:ℕ):ℝ)≤a+1 by dsimp[a];push_cast;linarith)
    have hU : 2*u/a≤2*(z+1)/a := by gcongr
    rw [abs_div,abs_neg,abs_of_pos ha]
    calc
      _ = (2*u/a)*(w*|(counterPolynomial s n).eval (w*u^2)|) := by ring
      _ ≤ (2*(z+1)/a)*(w*(C*((max 1 w)^n*B^n))) := by gcongr
      _ = (w*(max 1 w)^n)*K := by unfold K;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hws.trans hwm) (by dsimp[K];positivity)
  have Hm (u:ℝ):Measurable (F u) := hA.mul ((counterPolynomial s (n+1)).continuous.measurable.comp (by fun_prop))
  have Dm (u:ℝ):Measurable (D u) := by
    have hP:= (counterPolynomial s n).continuous.measurable.comp (show Measurable (fun ξ:E3=>physicalFrequencySq ξ*u^2) by fun_prop)
    exact (hA.mul (hP.neg.div_const _)).mul (by fun_prop)
  have hFi := packetLocal_integrable (s:=s) (n+1) (show ((n+1:ℕ):ℝ)≤a+1 by dsimp[a];push_cast;linarith) hA hi hw z
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D)
    (bound:=fun ξ:E3=>(|A ξ|+|A ξ| *physicalFrequencySq ξ^(a+1))*K) (Ioo_mem_nhds hz (lt_add_one z))
    (Eventually.of_forall (fun u=>(Hm u).aestronglyMeasurable)) hFi (Dm z).aestronglyMeasurable _ ((hi.norm.add hw).mul_const K) _
  · filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
    intro u hu;let w:=physicalFrequencySq ξ;have hp:0<w:=frequency_pos hξ
    change |A ξ*(-(counterPolynomial s n).eval (w*u^2)/a)*(w*(2*u))|≤(|A ξ|+|A ξ| *w^(a+1))*K
    rw [abs_mul,abs_mul,abs_of_pos (mul_pos hp (by linarith [hu.1])),mul_assoc]
    have H:=mul_le_mul_of_nonneg_left (hbound u w hu.1 hu.2 hp) (abs_nonneg (A ξ))
    linarith only [H]
  · filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
    intro u hu;let w:=physicalFrequencySq ξ
    have hb:HasDerivAt (fun t:ℝ=>w*t^2) (w*(2*u)) u := by apply ((hasDerivAt_pow 2 u).const_mul w).congr_deriv;norm_num
    apply ((((counterPolynomial s (n+1)).hasDerivAt (w*u^2)).comp u hb).const_mul (A ξ)).congr_deriv
    rw [counterPolynomial_derivative,eval_mul,eval_neg,eval_C];dsimp[D,a,w];ring

private theorem response_lift {d z F':ℝ}{F:ℝ→ℝ}(hz:0<z)(hF:HasDerivAt F F' z):
    subtractedRadialResponse d (fun t:ℝ=>t^(3-d)*F t) z=z^(4-2*d)*F' := by
  have hd:HasDerivAt (fun t:ℝ=>t^(3-d)*F t) ((3-d)*z^(3-d-1)*F z+z^(3-d)*F') z := (hasDerivAt_rpow_const (p:=3-d) (Or.inl hz.ne')).mul hF
  rw [subtractedRadialResponse,hd.deriv,rpow_sub hz (3-d) 1,rpow_one]
  have hs:z*z^(3-d)/z^d=z^(4-2*d) := by
    conv_lhs => enter [1,1];rw [←rpow_one z]
    rw [←rpow_add hz,←rpow_sub hz];congr 1;ring
  rw [←hs];field_simp[hz.ne',(rpow_pos_of_pos hz d).ne'];ring

theorem packet_raw_response {a z:ℝ}(ha:0<a)(hz:0<z)(x:E3){g θ:E3→ℝ}
    (hgm:Measurable g)(hg:Integrable g)(hθ:Measurable θ):
    subtractedRadialResponse (3/2+a) (sourcedField (3/2+a) (fourierPacket g θ) x) z =
      z^(4-2*(3/2+a))*(∫ξ:E3,spectralAmplitude g θ x ξ*deriv (modeProfile a) (physicalFrequencySq ξ*z^2)*(physicalFrequencySq ξ*(2*z))) := by
  let d:=3/2+a;let A:=spectralAmplitude g θ x
  let F:=fun t:ℝ=>∫ξ:E3,A ξ*modeProfile a (physicalFrequencySq ξ*t^2)
  have hF:=(packet_radial_derivative ha hz (amplitude_meas hgm hθ x) (amplitude_integrable hg hθ x)).2
  have he:sourcedField d (fourierPacket g θ) x=ᶠ[𝓝 z] fun t:ℝ => t^(3-d)*F t := by
    filter_upwards [lt_mem_nhds hz] with t ht
    have H:=finite_packet_profile ha ht x hg hθ
    change t^(d-3)*sourcedField d (fourierPacket g θ) x t=F t at H
    rw [←H,←mul_assoc,←rpow_add ht,show (3-d)+(d-3)=0 by ring,rpow_zero,one_mul]
  change subtractedRadialResponse d (sourcedField d (fourierPacket g θ) x) z=_
  calc
    _ = subtractedRadialResponse d (fun t:ℝ=>t^(3-d)*F t) z := by unfold subtractedRadialResponse;rw [he.deriv_eq,he.self_of_nhds]
    _ = _ := response_lift hz hF

theorem packet_base_momentum {s z:ℝ}(hz:0<z)(x:E3)(g θ:E3→ℝ) :
    packetCanonicalMomentum s 0 g θ x z=subtractedRadialResponse (3/2+s) (sourcedField (3/2+s) (fourierPacket g θ) x) z := by
  have hct : packetCounterField s 0 (spectralAmplitude g θ x) = fun t:ℝ => t^(3-(3/2+s))*(fun _ : ℝ=>fourierPacket g θ x) t := by
    funext t;simp [packetCounterField,packetLocalPolynomial,counterPolynomial,spectralAmplitude,fourierPacket]
  unfold packetCanonicalMomentum;rw [Nat.cast_zero,add_zero,hct,response_lift hz (hasDerivAt_const z (fourierPacket g θ x)),mul_zero,sub_zero]

/-- True finite canonical momentum in each raised strip: corrected momentum
is the lower-strip weighted field remainder, *including* the differentiated
local subtraction. -/
theorem packet_raised_momentum {s z:ℝ}(hs:0<s)(hz:0<z)(n:ℕ)(x:E3){g θ:E3→ℝ}
    (hgm:Measurable g)(hg:Integrable g)(hθ:Measurable θ)(hw:HasSpectralMoment g (s+n+1)):
    packetCanonicalMomentum s (n+1) g θ x z =
      (-2/(s+n))*(∫ξ:E3,(spectralAmplitude g θ x ξ*(physicalFrequencySq ξ)^(s+n+1))*
        normalizedProfileRemainder s n (physicalFrequencySq ξ*z^2)) := by
  let a:=s+n;let d:=3/2+(a+1);let A:=spectralAmplitude g θ x
  have ha:0<a:=by dsimp[a];positivity
  have ha1:0<a+1:=by linarith
  have hcast:s+((n+1:ℕ):ℝ)=a+1:=by dsimp[a];push_cast;ring
  have hAm:=amplitude_meas hgm hθ x;have hAi:=amplitude_integrable hg hθ x
  obtain ⟨hUi,_⟩:=packet_radial_derivative ha1 hz hAm hAi
  obtain ⟨hPi,hPd⟩:=local_derivative hs hz n hAm hAi (amplitude_moment hgm hθ x hw)
  have hct:packetCounterField s (n+1) A = fun t:ℝ=>t^(3-d)*packetLocalPolynomial s (n+1) A t := by funext t;unfold packetCounterField;rw[hcast]
  unfold packetCanonicalMomentum;rw [hcast,packet_raw_response ha1 hz x hgm hg hθ,hct,response_lift hz hPd,←mul_sub,
    ←integral_sub hUi hPi,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae;filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
  let w:=physicalFrequencySq ξ;have hp:0<w:=frequency_pos hξ
  change z^(4-2*d)*(A ξ*deriv (modeProfile (a+1)) (w*z^2)*(w*(2*z))-A ξ*(-(counterPolynomial s n).eval (w*z^2)/a)*(w*(2*z)))=
    (-2/a)*((A ξ*w^(a+1))*((modeProfile a (w*z^2)-(counterPolynomial s n).eval (w*z^2))/(w*z^2)^a))
  rw [(modeProfile_succ_derivative ha (mul_pos hp (sq_pos_of_pos hz))).deriv,show 4-2*d= -(1+2*a) by dsimp[d];ring,rpow_neg hz.le,rpow_add hz,rpow_one,rpow_add_one hp.ne']
  have hpow:(w*z^2)^a=w^a*z^(2*a) := by rw [Real.mul_rpow hp.le (sq_nonneg _),←rpow_natCast z 2,←rpow_mul hz.le];norm_num
  rw [hpow];field_simp[ha.ne',hz.ne',(rpow_pos_of_pos hz (2*a)).ne',(rpow_pos_of_pos hp a).ne'];ring

#print axioms packet_raised_momentum
end
end AdS4CFT3.Scalar
