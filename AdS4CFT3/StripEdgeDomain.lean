import AdS4CFT3.StripEdgeOriginal
/-! # The pole-free strip is the exact integrability domain at positive rank
No formal analytic continuation or finite value produced by Lean's
Bochner integral outside its integrability domain is used. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
lemma coeff_pos {k:ℕ} (hk:0<k) (n:ℕ) (a:ℝ):0<coeff k n a:=by unfold coeff;positivity
lemma gas_residue {k:ℕ} (hk:0<k) (n:ℕ) (a:ℝ):
    Tendsto (fun T:ℝ=>Mixed.Z (w T) a k n/T^n) atTop (𝓝 (coeff k n a)):=by
  have H:=(mass_limit hk n a).const_mul (coeff k n a)
  rw [mul_one] at H;apply H.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT;exact (partition_chart hk n hT a).symm
theorem nonintegrable_right {k n:ℕ} (hk:0<k) (hn:0<n) (a:ℝ) {v:ℝ} (hv:1≤v):¬Integrable (@Mixed.mask n v a k):=by
  intro hi
  have h0:=Mixed.mask_int hk (by norm_num:|(0:ℝ)|<1) a n
  let C:=((∫x:Vec n,Mixed.mask 0 a k x)+(∫x:Vec n,Mixed.mask v a k x))/(n.factorial:ℝ)
  have hB:∀ᶠ T:ℝ in atTop,Mixed.Z (w T) a k n/T^n≤C/T^n:=by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    have ht:0<T:=by linarith
    have hw:0≤w T:=by unfold w;exact sub_nonneg.mpr ((div_le_one ht).mpr hT)
    have hwv:w T≤v:=by unfold w;linarith only [hv,div_pos zero_lt_one ht]
    have H:=(Mixed.mask_int hk (admissible hT) a n)
    have hle (x:Vec n):Mixed.mask (w T) a k x≤Mixed.mask 0 a k x+Mixed.mask v a k x:=by
      have hb:0≤minor k x*exp (-RealMass.delta a k x):=mul_nonneg (minor_bounds hk x).1 (exp_pos _).le
      unfold Mixed.mask Tilt.maskedMinor;simp only [zero_mul,zero_div,exp_zero,one_mul,mul_assoc]
      let b:=minor k x*exp (-RealMass.delta a k x)
      change exp (w T*total x/2)*b≤b+exp (v*total x/2)*b
      rcases le_total 0 (total x) with hx|hx
      · exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hwv hx) (by norm_num))) hb).trans (le_add_of_nonneg_left hb)
      · exact (mul_le_of_le_one_left hb (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw hx) (by norm_num)))).trans (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le hb))
    have Hm:=integral_mono H (h0.add hi) hle
    simp only [Pi.add_apply,integral_add h0 hi] at Hm
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right Hm (by positivity)) (pow_nonneg ht.le n)
  have H:=squeeze_zero' (f:=fun T:ℝ=>Mixed.Z (w T) a k n/T^n)
    (show ∀ᶠ T:ℝ in atTop,0≤Mixed.Z (w T) a k n/T^n by filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT;exact div_nonneg (Mixed.Zpos hk (admissible hT) a n).le (pow_nonneg (by linarith) n)) hB
    ((tendsto_const_nhds (x:=C)).div_atTop (tendsto_pow_atTop hn.ne'))
  exact (coeff_pos hk n a).ne' (tendsto_nhds_unique (gas_residue hk n a) H)
lemma mask_neg {n:ℕ} (k:ℕ) (a v:ℝ) (x:Vec n):Mixed.mask v a k (-x)=Mixed.mask (-v) a k x:=by
  have hd:RealMass.delta a k (-x)=RealMass.delta a k x:=by
    unfold RealMass.delta pairSum
    simp only [Pi.neg_apply,show ∀s t:ℝ,-s- -t= -(s-t) by intros;ring,neg_div,RealMass.corr_even]
  simp only [Mixed.mask,Tilt.maskedMinor,hd,total_neg,minor_neg,mul_neg,neg_mul]
theorem exact_domain {k n:ℕ} (hk:0<k) (hn:0<n) (a v:ℝ):
    Integrable (@Mixed.mask n v a k) ↔ |v|<1:=by
  refine ⟨fun hi=>?_,fun h=>Mixed.mask_int hk h a n⟩
  apply abs_lt.mpr;constructor
  · by_contra! h
    have hi':=(Measure.measurePreserving_neg (volume:Measure (Vec n))).integrable_comp_of_integrable hi
    change Integrable (fun x:Vec n=>Mixed.mask v a k (-x)) at hi'
    simp_rw [mask_neg] at hi'
    exact nonintegrable_right hk hn a (by linarith:1≤ -v) hi'
  · by_contra! h;exact nonintegrable_right hk hn a h hi
lemma inverse_edge:Tendsto (fun s:ℝ=>(1-s)⁻¹) (𝓝[<] (1:ℝ)) atTop:=by
  apply tendsto_inv_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · have H:Continuous (fun s:ℝ=>1-s):=continuous_const.sub continuous_id
    simpa only [sub_self] using (H.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  · filter_upwards [self_mem_nhdsWithin (a:=(1:ℝ)) (s:=Iio 1)] with s hs;change 0<1-s;exact sub_pos.mpr (show s<1 from hs)
theorem positive_edge {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ):
    let c:=coeff k n (LDP.a m)
    0<c ∧ Tendsto (fun s:ℝ=>(1-s)^n*(Mixed.sourceZ k n m (Complex.I*s)).re) (𝓝[<] 1) (𝓝 c):=by
  refine ⟨coeff_pos hk n _,?_⟩
  apply ((partition_pole hk n m).comp inverse_edge).congr'
  filter_upwards [self_mem_nhdsWithin (a:=(1:ℝ)) (s:=Iio 1)] with s hs
  change _/(1-s)⁻¹^n=_
  rw [show w ((1-s)⁻¹)=s by simp [w],inv_pow,div_inv_eq_mul,mul_comm]
end AdS4CFT3.MassGas.Edge
