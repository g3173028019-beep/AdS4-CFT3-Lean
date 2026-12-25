import AdS4CFT3.HorizonSoundKernel
/-! # The incoming Green operator on the actual whole radial interval
Uniform operator contraction, horizon normalization, and continuous
frequency dependence, without replacing the horizon by a numerical cutoff. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.SoundK
lemma weighted{s:ℝ}(hs:1≤s)(Y:X){u:ℝ}(hu:u∈Icc (0:ℝ) 1):
 V s Y u=∫v in u..1,kernel s u v*raw Y v:=by
  rcases hu.2.eq_or_lt with rfl|ul
  · simp [V,base,tail]
  have a:IntervalIntegrable (raw Y) volume u 1:=(rawC Y).intervalIntegrable _ _
  have b:=tailInt (show 0≤s by linarith) Y u 1
  unfold V base tail
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub a (b.const_mul _),←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr;intro v hv
  rw [uIcc_of_le ul.le] at hv
  rcases hv.2.eq_or_lt with rfl|vl
  · simp [raw1]
  have U:u∈Ico (0:ℝ) 1:=⟨hu.1,ul⟩
  have W:v∈Ico (0:ℝ) 1:=⟨hu.1.trans hv.1,vl⟩
  have d:0≤dep v-dep u:=by rw [depE W,depE U];exact sub_nonneg.mpr (ComplexMode.depth_mono (by norm_num) U W hv.1)
  dsimp only;unfold kernel gap theta decay;rw [max_eq_right d,depE U]
  have e:Real.exp (2*s*(DC.depth 0 u))*Real.exp (-2*s*dep v)=Real.exp (-2*s*(dep v-DC.depth 0 u)):=by rw [←Real.exp_add];congr 1;ring
  rw [←mul_assoc,e];ring
lemma kernM(s u:ℝ):Measurable (kernel s u):=by
  unfold kernel theta decay gap
  exact (measurable_const.sub (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.max (depM.sub measurable_const))))).div_const _
lemma bound(s:ℝ)(hs:1≤s)(Y:X){u:ℝ}(h:u∈Icc (0:ℝ) 1):
    ‖V s Y u‖≤(1/2)*‖Y‖*(1-u):=by
  rw [weighted hs Y h]
  have p:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun v=>kernel s u v*raw Y v) (a:=u) (b:=1) (C:=(1/2)*‖Y‖) (fun v _=>by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0≤kernel s u v from (theta_bound hs (le_max_left _ _)).1)]
    exact mul_le_mul (theta_bound hs (le_max_left _ _)).2 (raw_le Y v) (norm_nonneg _) (by norm_num))
  simpa [abs_of_nonneg (sub_nonneg.mpr h.2)] using p
lemma kernelInt{s:ℝ}(hs:1≤s)(Y:X)(u a b:ℝ):IntervalIntegrable (fun v=>kernel s u v*raw Y v) volume a b:=by
  apply boundInt ((kernM _ _).mul (rawC Y).measurable) (C:=(1/2)*‖Y‖)
  intro v;change ‖kernel s u v*raw Y v‖≤_;rw[norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0≤kernel s u v from (theta_bound hs (le_max_left _ _)).1)]
  exact mul_le_mul (theta_bound hs (le_max_left _ _)).2 (raw_le Y v) (norm_nonneg _) (by norm_num)
lemma VC {s:ℝ}(hs:1≤s)(Y:X):Continuous (fun u:DC.Dom=>V s Y u):=by
  apply continuous_iff_continuousAt.2;intro u
  rcases u.property.2.eq_or_lt with e|lt
  · change Tendsto _ _ (𝓝 (V s Y (u:ℝ)))
    have z:V s Y 1=0:=by simp [V,base,tail]
    rw [e,z]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _=>norm_nonneg _) (fun v=>bound s hs Y v.property)
    have t:Continuous (fun v:DC.Dom=>(1/2:ℝ)*‖Y‖*(1-(v:ℝ))):=by fun_prop
    simpa [e] using t.continuousAt (x:=u) |>.tendsto
  · have d:ContinuousAt (DC.depth 0) (u:ℝ):=(DC.depthD (by norm_num) u.property.1 lt).continuousAt
    have c1:Continuous (base Y):=baseC Y
    have c2:Continuous (tail s Y):=tailC (by linarith) Y
    have h:ContinuousAt (V s Y) (u:ℝ):=by unfold V;fun_prop
    exact h.comp (f:=fun v:DC.Dom=>(v:ℝ)) continuous_subtype_val.continuousAt
def op(s:ℝ)(hs:1≤s)(Y:X):X:=⟨_,VC hs Y⟩
lemma subV(s:ℝ)(hs:1≤s)(Y Z:X){u:ℝ}(h:u∈Icc (0:ℝ) 1):V s (Y-Z) u=V s Y u-V s Z u:=by
  rw [weighted hs _ h,weighted hs _ h,weighted hs _ h,←intervalIntegral.integral_sub (kernelInt hs Y ..) (kernelInt hs Z ..)]
  apply intervalIntegral.integral_congr;intro t _;simp [raw];ring
lemma normV(s:ℝ)(hs:1≤s)(Y:X):‖op s hs Y‖≤1/2*‖Y‖:=by
  apply (ContinuousMap.norm_le _ (by positivity)).2;intro u
  exact (bound s hs Y u.property).trans ((mul_le_of_le_one_right (by positivity) (by linarith [u.property.1])))
lemma vary {s t:ℝ}(hs:1≤s)(ht:1≤t)(Y:X):‖op s hs Y-op t ht Y‖≤(1/2)*‖s-t‖*‖Y‖:=by
  apply (ContinuousMap.norm_le _ (by positivity)).2;intro u
  change ‖V s Y u-V t Y u‖≤_
  rw [weighted hs Y u.property,weighted ht Y u.property,←intervalIntegral.integral_sub (kernelInt hs Y ..) (kernelInt ht Y ..)]
  have b:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun v=>kernel s u v*raw Y v-kernel t u v*raw Y v) (a:=(u:ℝ)) (b:=1) (C:=(1/2)*‖s-t‖*‖Y‖) (fun v _=>by
    rw [←sub_mul,norm_mul];exact mul_le_mul (theta_lip hs ht (le_max_left _ _)) (raw_le Y v) (norm_nonneg _) (by positivity))
  rw [abs_of_nonneg (sub_nonneg.mpr u.property.2)] at b
  exact b.trans (mul_le_of_le_one_right (by positivity) (by linarith [u.property.1]))
end AdS4CFT3.Planar.Hor.SoundK
