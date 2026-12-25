import AdS4CFT3.HorizonSoundFlux
/-! # Universal incoming Volterra operator on arbitrary continuous profiles
The value of the integrand at the single endpoint v=1 is set to zero;
this does not change a Lebesgue integral. No horizon cutoff is inserted. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.Green
open SoundK
def atom(W:X)(v:ℝ):ℝ:=if v=1 then 0 else W (DC.clip v)
def base(W:X)(u:ℝ):=∫v in u..1,atom W v
def tail(s:ℝ)(W:X)(u:ℝ):=∫v in u..1,decay s (dep v)*atom W v
def flux(s:ℝ)(W:X)(u:ℝ):=plus s u*tail s W u
def val(s:ℝ)(W:X)(u:ℝ):=(base W u-flux s W u)/(2*s)
lemma atomM(W:X):Measurable (atom W):=measurable_const.ite (measurableSet_singleton (1:ℝ)) (W.continuous.comp DC.clipC).measurable
lemma atomC(W:X){u:ℝ}(h:u≠1):ContinuousAt (atom W) u:=by
  apply (W.continuous.comp DC.clipC).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds h] with v hv using (if_neg hv)
lemma atom_le(W:X)(v:ℝ):‖atom W v‖≤‖W‖:=by unfold atom;split_ifs <;> first | simpa using norm_nonneg W | exact W.norm_coe_le_norm _
lemma int(W:X)(u v:ℝ):IntervalIntegrable (atom W) volume u v:=boundInt (atomM W) (atom_le W) u v
lemma decM(s:ℝ)(W:X):Measurable (fun v=>decay s (dep v)*atom W v):=
  (Real.continuous_exp.measurable.comp (measurable_const.mul depM)).mul (atomM W)
lemma eint{s:ℝ}(hs:0≤s)(W:X)(u v:ℝ):IntervalIntegrable (fun t=>decay s (dep t)*atom W t) volume u v:=by
  apply boundInt (decM s W) (C:=‖W‖);intro t
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (show 0<decay s (dep t) from Real.exp_pos _)]
  simpa using mul_le_mul (decay_le hs (dep_pos t)) (atom_le W t) (norm_nonneg _) zero_le_one
lemma baseC(W:X):Continuous (base W):=primitiveC (int W)
lemma tailC{s:ℝ}(hs:0≤s)(W:X):Continuous (tail s W):=primitiveC (eint hs W)
lemma val_form{s u:ℝ}(hs:1≤s)(W:X)(hu:u∈Icc (0:ℝ) 1):
    val s W u=∫v in u..1,kernel s u v*atom W v:=by
  rcases hu.2.eq_or_lt with rfl|ul
  · simp [val,flux,base,tail]
  unfold val flux base tail plus
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub (int W ..) ((eint (show 0≤s by linarith) W u 1).const_mul _),←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr;intro v hv;rw [uIcc_of_le ul.le] at hv;dsimp only
  rcases hv.2.eq_or_lt with rfl|vl
  · simp [atom]
  have U:u∈Ico (0:ℝ) 1:=⟨hu.1,ul⟩
  have V:v∈Ico (0:ℝ) 1:=⟨hu.1.trans hv.1,vl⟩
  have d:0≤dep v-dep u:=by rw [depE U,depE V];exact sub_nonneg.mpr (ComplexMode.depth_mono (by norm_num) U V hv.1)
  unfold kernel gap theta decay;rw[max_eq_right d,depE U,←mul_assoc,←Real.exp_add]
  rw[show (2*s*DC.depth 0 u+ -2*s*dep v)= -2*s*(dep v-DC.depth 0 u) by ring];ring
lemma flux_form{s u:ℝ}(W:X)(hu:u∈Ico (0:ℝ) 1):
    flux s W u=∫v in u..1,decay s (gap u v)*atom W v:=by
  unfold flux plus tail;rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro v hv
  rw [uIcc_of_le hu.2.le] at hv;dsimp only
  rcases hv.2.eq_or_lt with rfl|vl
  · simp [atom]
  have H:v∈Ico (0:ℝ) 1:=⟨hu.1.trans hv.1,vl⟩
  have d:0≤dep v-dep u:=by rw [depE H,depE hu];exact sub_nonneg.mpr (ComplexMode.depth_mono (by norm_num) hu H hv.1)
  unfold gap decay;rw [max_eq_right d,depE hu,←mul_assoc,←Real.exp_add];congr 2;ring
lemma bound{s u:ℝ}(hs:1≤s)(W:X)(h:u∈Icc (0:ℝ) 1):
    ‖val s W u‖≤(1/2)*‖W‖*(1-u):=by
  rw[val_form hs W h]
  have a:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun v=>kernel s u v*atom W v) (a:=u) (b:=1) (C:=(1/2)*‖W‖) (fun v _=>by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0≤kernel s u v from (theta_bound hs (le_max_left _ _)).1)]
    exact mul_le_mul (theta_bound hs (le_max_left _ _)).2 (atom_le W v) (norm_nonneg _) (by norm_num))
  simpa [abs_of_nonneg (sub_nonneg.mpr h.2)] using a
lemma flux_bound{s u:ℝ}(hs:0≤s)(W:X)(h:u∈Ico (0:ℝ) 1):‖flux s W u‖≤‖W‖*(1-u):=by
  rw [flux_form W h]
  have a:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun v=>decay s (gap u v)*atom W v) (a:=u) (b:=1) (C:=‖W‖) (fun v _=>by
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (show 0<decay s (gap u v) from Real.exp_pos _)]
    simpa [gap] using mul_le_mul (decay_le hs (le_max_left ..)) (atom_le W v) (norm_nonneg _) zero_le_one)
  simpa [abs_of_nonneg (sub_nonneg.mpr h.2.le)] using a
lemma valC{s:ℝ}(hs:1≤s)(W:X):Continuous (fun u:DC.Dom=>val s W u):=by
  apply continuous_iff_continuousAt.2;intro u
  rcases u.property.2.eq_or_lt with e|lt
  · change Tendsto _ _ (𝓝 (val s W (u:ℝ)))
    have z:val s W 1=0:=by simp [val,flux,base,tail]
    rw [e,z];apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _=>norm_nonneg _) (fun v=>bound hs W v.property)
    have c:Continuous (fun v:DC.Dom=>(1/2:ℝ)*‖W‖*(1-(v:ℝ))):=by fun_prop
    simpa [e] using c.continuousAt (x:=u) |>.tendsto
  · have d:ContinuousAt (DC.depth 0) (u:ℝ):=(DC.depthD (by norm_num) u.property.1 lt).continuousAt
    have a:=baseC W;have b:=tailC (show 0≤s by linarith) W
    have l:ContinuousAt (val s W) (u:ℝ):=by unfold val flux plus;fun_prop
    exact l.comp (f:=fun v:DC.Dom=>(v:ℝ)) continuous_subtype_val.continuousAt
lemma fluxD{s u:ℝ}(hs:0≤s)(W:X)(h:u∈Ico (0:ℝ) 1):
    HasDerivAt (flux s W) (2*s/Master.ff u*flux s W u-atom W u) u:=by
  have a:HasDerivAt (tail s W) (-(decay s (dep u)*atom W u)) u:=by
    apply intervalIntegral.integral_hasDerivAt_left (eint hs W ..) (decM s W).stronglyMeasurable.stronglyMeasurableAtFilter
    have c:=depC h;have d:=atomC W h.2.ne;unfold decay;fun_prop
  apply ((plusD s h).fun_mul a).congr_deriv;unfold flux
  linear_combination (norm:=ring) -atom W u*(exp_cancel s h)
lemma valD{s u:ℝ}(hs:1≤s)(W:X)(h:u∈Ico (0:ℝ) 1):
    HasDerivAt (val s W) (-(flux s W u/Master.ff u)) u:=by
  have a:HasDerivAt (base W) (-atom W u) u:=
    intervalIntegral.integral_hasDerivAt_left (int W ..) (atomM W).stronglyMeasurable.stronglyMeasurableAtFilter (atomC W h.2.ne)
  apply ((a.fun_sub (fluxD (show 0≤s by linarith) W h)).div_const (2*s)).congr_deriv
  field_simp [(fpos h).ne',show s≠0 by linarith] <;> ring
end AdS4CFT3.Planar.Hor.Green
