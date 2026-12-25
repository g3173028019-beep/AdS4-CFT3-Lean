import AdS4CFT3.SphereAbelModes
import Mathlib.Analysis.Normed.Group.Tannery

/-! Two justified limiting operations identify the mass-integrated free energy
with Abel-summed integrated Fourier modes. The interior removable resonance
requires care: the pointwise Abel density there is zero, not 1/12, which is
legitimate only after passing to an actual integral. -/
namespace AdS4CFT3.Scalar.SphereFlow
open Real MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section

private def partialA (a:ℝ)(N:ℕ)(t:ℝ):ℝ:=π/3*dropWeight t*(∑k∈Finset.range N,waveTerm a (2*π*t) k)
private theorem pbound {t:ℝ}(h:t∈Icc 0 1):|dropWeight t|≤1:=by
  have T:t^2≤1:=by nlinarith[mul_nonneg (sub_nonneg.mpr h.2) (show 0≤1+t by linarith[h.1])]
  have A:|1/4-t^2|≤1:=abs_le.mpr ⟨by linarith,by linarith[sq_nonneg t]⟩
  unfold dropWeight;rw[abs_mul,abs_of_nonneg h.1];exact (mul_le_mul h.2 A (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem partial_bound {a:ℝ}(ha:0≤a)(hA:a<1)(N:ℕ){t:ℝ}(ht:t∈Icc 0 1):
    |partialA a N t|≤π/3*∑'k:ℕ,a^k:=by
  have H(k:ℕ):|waveTerm a (2*π*t) k|≤a^k:=by
    unfold waveTerm;rw[abs_mul,abs_mul,abs_pow,abs_neg,abs_of_nonneg ha]
    exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans (mul_le_of_le_one_right (by positivity) hA.le)
  have J:|∑k∈Finset.range N,waveTerm a (2*π*t) k|≤∑'k:ℕ,a^k:=(Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun k _=>H k)).trans ((summable_geometric_of_lt_one ha hA).sum_le_tsum _ (fun _ _=>by positivity)))
  unfold partialA;rw[abs_mul,abs_mul,abs_of_pos (by positivity : 0<π/3)]
  exact mul_le_mul (mul_le_of_le_one_right (by positivity) (pbound ht)) J (abs_nonneg _) (by positivity)

private theorem modes_integral_sum (a b:ℝ)(N:ℕ):
    (∫t in 0..b,partialA a N t)=∑k∈Finset.range N,integratedTerm a b k:=by
  let F:=fun (k:ℕ)(t:ℝ)=>(π/3*((-a)^k*a))*(dropWeight t*sin (freq k*t))
  have I (k:ℕ):IntervalIntegrable (F k) volume 0 b:=(show Continuous (F k) by unfold F dropWeight;fun_prop).intervalIntegrable _ _
  have E(t:ℝ):partialA a N t=∑k∈Finset.range N,F k t:=by
    unfold partialA;rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro k _
    unfold F freq waveTerm;rw[show ((k:ℝ)+1)*(2*π*t)=(2*π*((k:ℝ)+1))*t by ring];ring
  simp_rw[E];rw[intervalIntegral.integral_finsetSum (fun i _=>I i)]
  apply Finset.sum_congr rfl;intro k _;unfold F integratedTerm;rw[intervalIntegral.integral_const_mul]

theorem abel_modes_limit {a b:ℝ}(ha:0≤a)(hA:a<1)(hb:0≤b)(hB:b≤1):
    Tendsto (fun N=>∑k∈Finset.range N,integratedTerm a b k) atTop (𝓝 (abelIntegral a b)):=by
  simp_rw[←modes_integral_sum]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F:=partialA a) (fun _=>π/3*∑'k:ℕ,a^k)
  · exact Eventually.of_forall fun N=>(show Measurable (partialA a N) by unfold partialA dropWeight waveTerm;fun_prop).aestronglyMeasurable
  · filter_upwards with N;filter_upwards with x hx;rw[uIoc_of_le hb] at hx;exact partial_bound ha hA N ⟨hx.1.le,hx.2.trans hB⟩
  · exact intervalIntegrable_const
  · filter_upwards with x _;exact (wave_partial_limit ha hA (2*π*x)).const_mul (π/3*dropWeight x)

theorem dropDensity_closed_integrable {b:ℝ}(hb:0≤b)(hB:b≤1):IntervalIntegrable dropDensity volume 0 b:=by
  obtain ⟨K,J⟩:∃K:ℝ,∀N:ℕ,∀u∈Icc 0 1,|finiteSlope N u|≤K:=⟨_, fun N _ h=>finiteSlope_uniform N h⟩
  rw[intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  apply (integrableOn_const (μ:=volume) (C:=K) measure_Ioc_lt_top.ne).mono' dropDensity_meas.aestronglyMeasurable
  filter_upwards[ae_restrict_of_ae (μ:=volume) (s:=Ioc 0 b) (volume.ae_ne (1:ℝ)),ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=b))] with x ne hx
  have Y:x<1:=lt_of_le_of_ne (hx.2.trans hB) ne
  exact le_of_tendsto ((finiteSlope_limit hx.1.le Y).norm) (Eventually.of_forall (fun m=>J m _ ⟨hx.1.le,Y.le⟩))

private theorem both_cos {t:ℝ}(ht:0≤t)(hT:t≤1)(ne:t≠1/2):cos (π*t)≠0:=by
  rcases lt_or_gt_of_ne ne with h|h
  · exact (cos_pos_of_mem_Ioo (show π*t∈Ioo (-(π/2)) (π/2) from ⟨by nlinarith[mul_nonneg pi_pos.le ht,pi_pos],by nlinarith[mul_pos pi_pos (sub_pos.mpr h)]⟩)).ne'
  · exact (cos_neg_of_pi_div_two_lt_of_lt (by nlinarith[mul_pos pi_pos (sub_pos.mpr h)]) (by nlinarith[mul_nonneg pi_pos.le (sub_nonneg.mpr hT),pi_pos])).ne

private theorem abel_ratio {a t:ℝ}(ha:0<a)(hA:a<1)(ne:t≠1/2)(C:cos (π*t)≠0):
    abelIntegrand a t=dropDensity t*(4*a*cos (π*t)^2/((1-a)^2+4*a*cos (π*t)^2)):=by
  have P:0<(1-a)^2+4*a*cos (π*t)^2:=by positivity
  have E:abelDen a (2*π*t)=(1-a)^2+4*a*cos (π*t)^2:=by unfold abelDen;rw[show 2*π*t=2*(π*t) by ring,cos_two_mul];ring
  rw[abelIntegrand,dropDensity,if_neg ne,abelWave,E,show 2*π*t=2*(π*t) by ring,sin_two_mul,tan_eq_sin_div_cos];unfold dropWeight;field_simp[P.ne',C] <;> ring

private theorem left_one_range:∀ᶠ a:ℝ in 𝓝[<]1,0<a ∧ a<1:=by
  filter_upwards[nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Iio 1) (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)),self_mem_nhdsWithin] with a ha hl using ⟨ha,hl⟩

theorem abel_integral_limit {b:ℝ}(hb:0≤b)(hB:b≤1):Tendsto (fun a=>abelIntegral a b) (𝓝[<]1) (𝓝 (fullFDrop b)):=by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F:=abelIntegrand) (fun t=>|dropDensity t|)
  · exact Eventually.of_forall fun a=>(show Measurable (abelIntegrand a) by unfold abelIntegrand abelWave abelDen dropWeight;fun_prop).aestronglyMeasurable
  · filter_upwards[left_one_range] with a ha
    filter_upwards[volume.ae_ne (1/2:ℝ)] with t ne ht;rw[uIoc_of_le hb] at ht
    have C:=both_cos ht.1.le (ht.2.trans hB) ne
    rw[abel_ratio ha.1 ha.2 ne C,Real.norm_eq_abs,abs_mul]
    have P:0<(1-a)^2+4*a*cos (π*t)^2:=by have aP:=ha.1;have aU:=ha.2;positivity
    have R:0≤4*a*cos (π*t)^2/((1-a)^2+4*a*cos (π*t)^2):=by have aP:=ha.1;positivity
    rw[abs_of_nonneg R];apply mul_le_of_le_one_right (abs_nonneg _)
    rw[div_le_one P];linarith[sq_nonneg (1-a)]
  · simpa only[Real.norm_eq_abs] using (dropDensity_closed_integrable hb hB).norm
  · filter_upwards[volume.ae_ne (1/2:ℝ)] with t ne ht;rw[uIoc_of_le hb] at ht
    have C:=both_cos ht.1.le (ht.2.trans hB) ne
    have D:ContinuousAt (fun a:ℝ=>dropDensity t*(4*a*cos (π*t)^2/((1-a)^2+4*a*cos (π*t)^2))) 1:=by
      have N:Continuous (fun a:ℝ=>4*a*cos (π*t)^2):=by fun_prop
      have M:Continuous (fun a:ℝ=>(1-a)^2+4*a*cos (π*t)^2):=by fun_prop
      have hn:(1-(1:ℝ))^2+4*1*cos (π*t)^2≠0:=by simpa only[sub_self,zero_pow (by decide : 2≠0),zero_add,mul_one] using (mul_ne_zero (by norm_num : (4:ℝ)≠0) (pow_ne_zero 2 C))
      exact continuousAt_const.mul (N.continuousAt.div M.continuousAt hn)
    have V:=D.continuousWithinAt.tendsto (s:=Iio 1)
    apply (show Tendsto _ (𝓝[<](1:ℝ)) (𝓝 (dropDensity t)) by convert V using 2;simp[C]).congr'
    filter_upwards[left_one_range] with a ha using (abel_ratio ha.1 ha.2 ne C).symm

#print axioms abel_integral_limit
#print axioms abel_modes_limit
end
end AdS4CFT3.Scalar.SphereFlow
