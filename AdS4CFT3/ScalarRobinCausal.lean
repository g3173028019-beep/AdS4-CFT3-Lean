import AdS4CFT3.ScalarRobinTime

/-! A genuine retarded time-domain distribution for the mixed scalar.
Its causal time primitive is bounded and continuous, including for low
orders where the raw mass integral of sin(Eτ)/E need not be absolute. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real ComplexConjugate MeasureTheory Set Filter
open scoped Topology
noncomputable section

def causalMode (s f c q t τ:ℝ):ℝ:=density s f c t/(q+t)*(1-cos (massEnergy q t*max τ 0))
def causalPrimitive (s f c q τ:ℝ):ℝ:=∫t in Ioi (0:ℝ),causalMode s f c q t τ

private theorem causalMode_meas (s f c q:ℝ):Measurable (fun p:ℝ×ℝ=>causalMode s f c q p.1 p.2) := by
  unfold causalMode massEnergy
  exact (((density_measurable s f c).comp measurable_fst).div (measurable_const.add measurable_fst)).mul (by fun_prop)

private theorem causalMode_bound {s c q t:ℝ}(hs:0<s)(ht:s<1)(hc:0<c)(hq:0≤q)(hT:0<t)(f τ:ℝ):
    0≤causalMode s f c q t τ ∧ causalMode s f c q t τ≤2*(density s f c t/(q+t)) := by
  have hr:0≤density s f c t/(q+t):=(div_pos (density_pos hs ht hc hT f) (add_pos_of_nonneg_of_pos hq hT)).le
  unfold causalMode;constructor
  · exact mul_nonneg hr (sub_nonneg.mpr (cos_le_one _))
  · rw[mul_comm (2:ℝ)];exact mul_le_mul_of_nonneg_left (by linarith[neg_one_le_cos (massEnergy q t*max τ 0)]) hr

theorem causal_support (s f c q:ℝ){τ:ℝ}(hτ:τ≤0):causalPrimitive s f c q τ=0 := by
  simp only[causalPrimitive,causalMode,max_eq_right hτ,mul_zero,cos_zero,sub_self,integral_zero]

theorem causal_bounded {s f c q:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(τ:ℝ):
    0≤causalPrimitive s f c q τ ∧ causalPrimitive s f c q τ ≤ 2*(1/(f+c*q^s)) := by
  have hG:=Stieltjes_nonneg hs ht hf hc hq
  have hp:=ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))
  have hn:∀ᵐ t ∂volume.restrict (Ioi 0),0≤causalMode s f c q t τ:= hp.mono (fun t h=>(causalMode_bound hs ht hc hq h f τ).1)
  refine ⟨integral_nonneg_of_ae hn,?_⟩
  have H:=integral_mono_of_nonneg hn (hG.1.const_mul 2) (hp.mono (fun t h=>(causalMode_bound hs ht hc hq h f τ).2))
  rw[integral_const_mul,hG.2] at H;exact H

theorem causal_continuous {s f c q:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q):Continuous (causalPrimitive s f c q) := by
  apply continuous_iff_continuousAt.mpr;intro τ
  let μ:=volume.restrict (Ioi (0:ℝ));let F:=fun y t=>causalMode s f c q t y
  have hG:=Stieltjes_nonneg hs ht hf hc hq
  apply tendsto_integral_filter_of_dominated_convergence (μ:=μ) (F:=F) (f:=F τ) (fun t=>2*(density s f c t/(q+t)))
  · exact Eventually.of_forall fun y=>((causalMode_meas s f c q).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · apply Eventually.of_forall;intro y
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht'
    have H:=causalMode_bound hs ht hc hq ht' f y;simpa only[F,Real.norm_of_nonneg H.1] using H.2
  · exact hG.1.const_mul 2
  · apply Eventually.of_forall;intro t
    have H:Continuous (fun y=>F y t):=by unfold F causalMode;fun_prop
    exact H.tendsto τ

private theorem damped_cos {p:ℝ}(hp:0<p)(E:ℝ):
    (∫τ in Ioi (0:ℝ),exp (-p*τ)*cos (E*τ))=p/(p^2+E^2) := by
  let Z:ℂ:=-(p:ℂ)+(E:ℂ)*Complex.I
  have hz:Z.re<0:=by simpa[Z] using neg_neg_of_pos hp
  have he(τ:ℝ):exp (-p*τ)*cos (E*τ)=(Complex.exp (Z*τ)).re := by
    rw[Complex.exp_re];simp[Z,Complex.mul_re,Complex.mul_im]
  simp_rw[he]
  have H:(∫τ in Ioi (0:ℝ),(Complex.exp (Z*τ)).re)=(∫τ in Ioi (0:ℝ),Complex.exp (Z*τ)).re:=integral_re (integrableOn_exp_mul_complex_Ioi hz _)
  rw[H,integral_exp_mul_complex_Ioi hz];simp only[Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  simp [Z,Complex.div_re,Complex.normSq_apply,pow_two]

private theorem damped_cos_integrable {p:ℝ}(hp:0<p)(E:ℝ):
    IntegrableOn (fun τ=>exp (-p*τ)*cos (E*τ)) (Ioi (0:ℝ)) := by
  apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0).mono' (by fun_prop)
  exact Eventually.of_forall (fun τ=>by rw[norm_mul,Real.norm_of_nonneg (exp_pos _).le];exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _))

private theorem damped_one_sub_cos {p E:ℝ}(hp:0<p)(hE:0<E):
    (∫τ in Ioi (0:ℝ),exp (-p*τ)*(1-cos (E*τ)))= E^2/(p*(p^2+E^2)) := by
  simp_rw[mul_sub,mul_one];rw[integral_sub (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) _) (damped_cos_integrable hp E),damped_cos hp,integral_exp_mul_Ioi (neg_neg_of_pos hp)]
  simp only[mul_zero,exp_zero];have h:p^2+E^2≠0:=by positivity
  field_simp;ring

/-- The Laplace transform of the time derivative of this bounded causal
primitive is exactly the Wick-axis response p ↦ 1/(f+c(q+p²)^s);
the theorem gives the primitive's ordinary, absolutely convergent transform. -/
theorem causal_Laplace {s f c q p:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(hp:0<p):
    IntegrableOn (fun τ=>exp (-p*τ)*causalPrimitive s f c q τ) (Ioi (0:ℝ)) ∧
    (∫τ in Ioi (0:ℝ),exp (-p*τ)*causalPrimitive s f c q τ)=1/(p*(f+c*(q+p^2)^s)) := by
  let μ:=volume.restrict (Ioi (0:ℝ));let F:=fun (t τ:ℝ)=>exp (-p*τ)*causalMode s f c q t τ
  have hG:=Stieltjes_nonneg hs ht hf hc hq
  have heI:=integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0
  have hI:Integrable (Function.uncurry F) (μ.prod μ) := by
    apply ((hG.1.const_mul 2).mul_prod heI).mono'
    · exact ( (by fun_prop:Measurable (fun z:ℝ×ℝ=>exp (-p*z.2))).mul (causalMode_meas s f c q)).aestronglyMeasurable
    · have hT:∀ᵐ z:ℝ×ℝ ∂μ.prod μ,0<z.1:=Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
      filter_upwards [hT] with z hz
      have H:=causalMode_bound hs ht hc hq hz f z.2
      change ‖exp (-p*z.2)*causalMode s f c q z.1 z.2‖≤_
      rw[Real.norm_of_nonneg (mul_nonneg (exp_pos _).le H.1),mul_comm (exp _)]
      exact mul_le_mul_of_nonneg_right H.2 (exp_pos _).le
  have hF(τ:ℝ):(∫t,F t τ ∂μ)=exp (-p*τ)*causalPrimitive s f c q τ:=by simp only[F,causalPrimitive,μ,integral_const_mul]
  refine ⟨(hI.swap.integral_prod_left).congr (Eventually.of_forall hF),?_⟩
  have hsingle(t:ℝ)(hT:0<t):(∫τ,F t τ ∂μ)=1/p*(density s f c t/(q+p^2+t)) := by
    let E:=massEnergy q t;have hE:0<E:=sqrt_pos.mpr (add_pos_of_nonneg_of_pos hq hT)
    have hsq:E^2=q+t:=Real.sq_sqrt (add_pos_of_nonneg_of_pos hq hT).le
    have hfun(y:ℝ)(hy:y∈Ioi (0:ℝ)):F t y=(density s f c t/(q+t))*(exp (-p*y)*(1-cos (E*y))):=by unfold F causalMode;rw[max_eq_left hy.le];ring
    change (∫τ in Ioi (0:ℝ),F t τ)=_
    rw[setIntegral_congr_fun measurableSet_Ioi hfun,integral_const_mul,damped_one_sub_cos hp hE,hsq]
    have hden:q+t≠0:=(add_pos_of_nonneg_of_pos hq hT).ne'
    rw[show p^2+(q+t)=q+p^2+t by ring];field_simp
  calc
    _ = ∫τ,(∫t,F t τ ∂μ) ∂μ := integral_congr_ae (Eventually.of_forall (fun τ=>(hF τ).symm))
    _ = ∫t,(∫τ,F t τ ∂μ) ∂μ := (integral_integral_swap hI).symm
    _ = ∫t,1/p*(density s f c t/(q+p^2+t)) ∂μ := integral_congr_ae ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono hsingle)
    _ = _ := by rw[integral_const_mul];change (1/p)*(∫t in Ioi (0:ℝ),density s f c t/(q+p^2+t))=_;rw[(Stieltjes_nonneg hs ht hf hc (add_nonneg hq (sq_nonneg p))).2,one_div_mul_one_div]

#print axioms causal_continuous
#print axioms causal_Laplace
end
end AdS4CFT3.Scalar.RobinSpectral
