import AdS4CFT3.ThermalBFRelative

/-! The convergent endpoint finite-part integral actually equals a
digamma difference. Evaluating an independent beta regulator is justified
by dominated convergence, not by assuming analytic continuation. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def betaGerm (b w:ℂ):ℂ:=Complex.Gamma (1+w)*Complex.Gamma b/Complex.Gamma (b+w)
lemma betaGerm_zero {b:ℂ}(B:0<b.re):betaGerm b 0=1:=by simp [betaGerm,Complex.Gamma_ne_zero_of_re_pos B]
lemma betaGerm_deriv {b:ℂ}(B:0<b.re):HasDerivAt (betaGerm b) (Complex.digamma 1-Complex.digamma b) 0:=by
  have H(z:ℂ)(Z:0<z.re):HasDerivAt (fun w:ℂ=>Complex.Gamma (z+w)) (deriv Complex.Gamma z) 0:=by
    simpa only[Function.comp_def,mul_one] using (gamma_pos_analytic Z).differentiableAt.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id' (0:ℂ)).const_add z) (add_zero z).symm
  have N:=Complex.Gamma_ne_zero_of_re_pos B
  have V:=((H 1 (by norm_num)).mul_const (Complex.Gamma b)).div (H b B) (by simpa only[add_zero] using N)
  apply V.congr_deriv;simp only[Pi.mul_apply,Function.comp_apply,add_zero,Complex.Gamma_one,one_mul]
  rw[Complex.digamma_def,logDeriv_apply,logDeriv_apply,Complex.Gamma_one,div_one];field_simp [N] <;> ring
lemma beta_sub_shifts {b:ℂ}(B:0<b.re){t:ℝ}(T:0<t):Complex.betaIntegral (t:ℂ) b-Complex.betaIntegral (t:ℂ) 1=(betaGerm b (t:ℂ)-1)/(t:ℂ):=by
  let z:ℂ:=t;have Z:0<z.re:=T;have N:z≠0:=Complex.ofReal_ne_zero.mpr T.ne'
  have K:0<(b+z).re:=by rw[Complex.add_re];linarith
  change Complex.betaIntegral z b-Complex.betaIntegral z 1=(betaGerm b z-1)/z
  rw[Complex.betaIntegral_eq_Gamma_mul_div _ _ Z B,Complex.betaIntegral_eq_Gamma_mul_div _ _ Z (by norm_num),Complex.Gamma_one,mul_one,betaGerm,add_comm z b,add_comm (1:ℂ) z,Complex.Gamma_add_one _ N]
  field_simp [N,Complex.Gamma_ne_zero_of_re_pos Z,Complex.Gamma_ne_zero_of_re_pos K] <;> ring
lemma betaDamped_eq {t y:ℝ}(Y:0<y)(b:ℂ):
    bfDamped (t:ℂ) 1 b y=betaRay (t:ℂ) b y-betaRay (t:ℂ) 1 y:=by
  unfold bfDamped bfDiff bfNumer betaRay;rw[add_comm y 1,posPower_quot _ Y (by positivity)]
  simp only[sub_eq_add_neg,neg_add_rev,posPower_add,posPower_neg,posPower_one Y];ring
lemma regulated_beta_limit {b:ℂ}(B:0<b.re):
    Tendsto (fun t:ℝ=>Complex.betaIntegral (t:ℂ) b-Complex.betaIntegral (t:ℂ) 1) (𝓝[>]0) (𝓝 (bfConstant b)):=by
  have P(y:ℝ):Tendsto (fun t:ℝ=>posPower (t:ℂ) (y/(y+1))) (𝓝[>]0) (𝓝 1):=by
    have C:Continuous (fun t:ℝ=>posPower (t:ℂ) (y/(y+1))):=by unfold posPower;fun_prop
    simpa only[Complex.ofReal_zero,posPower_0] using C.continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=0)
  apply (bf_damping_limit (a:=fun t:ℝ=>(t:ℂ)) (u:=fun _=>1) B (fun t T=>⟨T.le,zero_le_one⟩) (fun y _=>P y)).congr'
  filter_upwards [self_mem_nhdsWithin] with t T;have Z:0<(t:ℂ).re:=T
  rw[←betaRay_value _ b,←betaRay_value _ 1,←integral_sub (betaRay_integrable Z B) (betaRay_integrable Z (by norm_num))]
  exact setIntegral_congr_fun measurableSet_Ioi (fun y Y=>betaDamped_eq Y b)
/-- Integral from the radial endpoint, evaluated with a separately
convergent regulator: q(b)=ψ(1)−ψ(b) for complex Re b>0. -/
theorem bfConstant_eq_digamma {b:ℂ}(B:0<b.re):bfConstant b=Complex.digamma 1-Complex.digamma b:=by
  let d:=Complex.digamma 1-Complex.digamma b
  have F:=bf_half_slope (d:=d/2) ((betaGerm_deriv B).congr_deriv (by change d=2*(d/2);ring))
  have V:=F.const_mul 2;rw[show 2*(d/2)=d by ring] at V
  apply tendsto_nhds_unique (regulated_beta_limit B)
  apply V.congr';filter_upwards [self_mem_nhdsWithin] with t T
  rw[betaGerm_zero B,beta_sub_shifts B (show 0<t from T)];ring
#print axioms bfConstant_eq_digamma
end
end AdS4CFT3.Scalar.Thermal
