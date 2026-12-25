import AdS4CFT3.ThermalQuotientConstrainedScalar

/-! Exact lapse of the full matched nonlinear seed, as an everywhere
finite sixth-degree polynomial in its signed UV source. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qCrossNorm (g γ u:ℝ):ℝ:=u*deriv qStatic u*deriv (qThird g γ) u
def qLapse4 (g γ u:ℝ):ℝ:=4*γ*∫x in (0:ℝ)..u,qCrossNorm g γ x
def qLapse6 (g γ u:ℝ):ℝ:=2*γ*∫x in (0:ℝ)..u,qSeedNorm (qThird g γ) x
def qNormalizedLapse (g γ s u:ℝ):ℝ:=qLapse2 γ u+s*(qLapse4 g γ u+s*qLapse6 g γ u)
lemma qCross_int (g γ:ℝ):IntervalIntegrable (qCrossNorm g γ) volume 0 1:=by
  have V:QGravitySeed (qThird g γ):=qCorrection_seed (qEffective_cont g γ)
  have N:=qSeed_static.finite.add V.finite;rw[intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at N ⊢
  have C:ContinuousOn (qCrossNorm g γ) (Ioo 0 1):=(continuousOn_id.mul (qSeed_static.regular.mono Ioo_subset_Ioc_self)).mul (V.regular.mono Ioo_subset_Ioc_self)
  apply N.mono' (C.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u U
  rw[Real.norm_eq_abs];change |u*deriv qStatic u*deriv (qThird g γ) u|≤u*(deriv qStatic u)^2+u*(deriv (qThird g γ) u)^2
  rw[abs_le];constructor <;> nlinarith [mul_nonneg U.1.le (sq_nonneg (deriv qStatic u-deriv (qThird g γ) u)),mul_nonneg U.1.le (sq_nonneg (deriv qStatic u+deriv (qThird g γ) u)),mul_nonneg U.1.le (sq_nonneg (deriv qStatic u)),mul_nonneg U.1.le (sq_nonneg (deriv (qThird g γ) u))]
lemma qLapse4_cont (g γ:ℝ):ContinuousOn (qLapse4 g γ) (Icc 0 1):=by
  have I:ContinuousOn (fun u=>∫s in (0:ℝ)..u,qCrossNorm g γ s) (Icc 0 1):=by simpa only[uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' (qCross_int g γ) (left_mem_uIcc (a:=(0:ℝ)) (b:=1))
  exact (continuousOn_const (c:=4*γ)).mul I
lemma qLapse6_cont (g γ:ℝ):ContinuousOn (qLapse6 g γ) (Icc 0 1):=qSolvedLapse_cont (qCorrection_seed (qEffective_cont g γ)) γ
lemma qInt_prefix {f:ℝ→ℝ}(F:IntervalIntegrable f volume 0 1){u:ℝ}(U:u∈Icc (0:ℝ) 1):IntervalIntegrable f volume 0 u:=by
  apply F.mono_set;rw[uIcc_of_le U.1,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right U.2
theorem exact_lapse_polynomial (g γ a:ℝ){u:ℝ}(U:u∈Icc (0:ℝ) 1):
    qSolvedLapse γ (qTaylorScalar g γ a) u=a^2*qNormalizedLapse g γ (a^2) u:=by
  have A:=qInt_prefix qNorm_integrable U;have B:=qInt_prefix (qCross_int g γ) U
  have V:QGravitySeed (qThird g γ):=qCorrection_seed (qEffective_cont g γ);have J:=qInt_prefix V.finite U
  have E:(∫x in (0:ℝ)..u,qSeedNorm (qTaylorScalar g γ a) x)=∫x in (0:ℝ)..u,(a^2*qNormSlope x+(2*a^4)*qCrossNorm g γ x+a^6*qSeedNorm (qThird g γ) x):=by
    rw[intervalIntegral.integral_of_le U.1,intervalIntegral.integral_of_le U.1,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae;filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=u))] with x X
    rw[qSeedNorm,(qTaylor_d g γ a ⟨X.1,X.2.le.trans U.2⟩).deriv];unfold qNormSlope qCrossNorm qSeedNorm;ring
  rw[qSolvedLapse,E,intervalIntegral.integral_add ((A.const_mul _).add (B.const_mul _)) (J.const_mul _),intervalIntegral.integral_add (A.const_mul _) (B.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold qNormalizedLapse qLapse2 qLapse4 qLapse6;ring
theorem exact_lapse_leading (g γ:ℝ){u:ℝ}(U:u∈Icc (0:ℝ) 1):
    Tendsto (fun a:ℝ=>qSolvedLapse γ (qTaylorScalar g γ a) u/a^2) (𝓝[≠]0) (𝓝 (qLapse2 γ u)):=by
  have C:Continuous (fun a:ℝ=>qNormalizedLapse g γ (a^2) u):=by unfold qNormalizedLapse;fun_prop
  have L:=C.continuousAt (x:=(0:ℝ)) |>.continuousWithinAt.tendsto (s:={0}ᶜ)
  apply (by simpa[qNormalizedLapse] using L : Tendsto (fun a:ℝ=>qNormalizedLapse g γ (a^2) u) (𝓝[≠]0) (𝓝 (qLapse2 γ u))).congr'
  filter_upwards[self_mem_nhdsWithin] with a H;rw[exact_lapse_polynomial g γ a U];field_simp[(show a≠0 from H)]
#print axioms exact_lapse_polynomial
end
end AdS4CFT3.Scalar.Thermal
