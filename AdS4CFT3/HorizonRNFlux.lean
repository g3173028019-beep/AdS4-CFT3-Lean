import AdS4CFT3.HorizonChargedChannels
/-! # Complex-frequency retarded flux for every subextremal RN horizon
The factor exp(-2s(τ(v)-τ(u))) has norm ≤1 throughout Re s≥0. The
whole-interval tail is O(1-u), including at arbitrarily small but positive
temperature. No expansion in charge or black-hole cutoff is made. -/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.RN.Kernel
abbrev X:=DC.Space
def atom(W:X)(v:ℝ):ℂ:=if v=1 then 0 else DC.lift W v
lemma atomM(W:X):Measurable (atom W):=measurable_const.ite (measurableSet_singleton (1:ℝ)) (DC.liftC W).measurable
lemma atomC(W:X){v:ℝ}(hv:v≠1):ContinuousAt (atom W) v:=by
 apply (DC.liftC W).continuousAt.congr_of_eventuallyEq
 filter_upwards [eventually_ne_nhds hv] with x hx using if_neg hx
lemma atomB(W:X)(v:ℝ):‖atom W v‖≤‖W‖:=by unfold atom;split_ifs <;> first | simpa using norm_nonneg W | exact DC.lift_bound ..
def ex(s:ℂ)(g:ℝ):=Complex.exp (-2*s*(g:ℂ))
lemma ex_le{s:ℂ}(hs:0≤s.re){g:ℝ}(hg:0≤g):‖ex s g‖≤1:=by
 rw[ex,Complex.norm_exp,Real.exp_le_one_iff];simp [Complex.mul_re];nlinarith [mul_nonneg hs hg]
lemma ext_non(a v:ℝ)(ha:a<3):0≤ComplexMode.ext a v:=by
 unfold ComplexMode.ext;split_ifs with hv
 · simpa [DC.depth] using ComplexMode.depth_mono ha (show (0:ℝ)∈Ico 0 1 by norm_num) hv hv.1
 · exact le_rfl
lemma extC{a u:ℝ}(ha:a<3)(h:u∈Ico (0:ℝ) 1):ContinuousAt (ComplexMode.ext a) u:=by
 rcases h.1.eq_or_lt with e|p
 · subst u
   have d:Tendsto (DC.depth a) (𝓝 (0:ℝ)) (𝓝 0):=by simpa [DC.depth] using (DC.depthD ha h.1 h.2).continuousAt.tendsto
   change Tendsto (fun u:ℝ=>if u∈Ico 0 1 then DC.depth a u else 0) _ _
   rw[show ComplexMode.ext a 0=0 by simp [ComplexMode.ext,h,DC.depth] ]
   exact d.mono_left inf_le_left |>.if (tendsto_const_nhds.mono_left inf_le_left)
 · apply (DC.depthD ha h.1 h.2).continuousAt.congr_of_eventuallyEq
   filter_upwards [isOpen_Ioo.mem_nhds (show u∈Ioo (0:ℝ) 1 from ⟨p,h.2⟩)] with v hv using if_pos ⟨hv.1.le,hv.2⟩
def g(a:ℝ)(s:ℂ)(W:X)(v:ℝ):=ex s (ComplexMode.ext a v)*atom W v
lemma gM{a:ℝ}(ha:a<3)(s:ℂ)(W:X):Measurable (g a s W):=by
 unfold g ex;exact (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (ComplexMode.ext_m ha)))).mul (atomM W)
lemma gi{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(W:X)(u v:ℝ):IntervalIntegrable (g a s W) volume u v:=by
 apply DC.bounded_int (gM ha s W) (C:=‖W‖) _ u v;intro t;rw[g,norm_mul]
 simpa using mul_le_mul (ex_le hs (ext_non a t ha)) (atomB W t) (norm_nonneg _) zero_le_one
def up(a:ℝ)(s:ℂ)(u:ℝ):=Complex.exp (2*s*(DC.depth a u:ℂ))
def tail(a:ℝ)(s:ℂ)(W:X)(u:ℝ):=∫v in u..1,g a s W v
def flux(a:ℝ)(s:ℂ)(W:X)(u:ℝ):=up a s u*tail a s W u
lemma upD{a u:ℝ}(ha:a<3)(s:ℂ)(h:u∈Ico (0:ℝ) 1):HasDerivAt (up a s) (2*s/(Planar.f a u:ℂ)*up a s u) u:=by
 apply ((((DC.depthD ha h.1 h.2).ofReal_comp.const_mul (2*s)).cexp)).congr_deriv
 unfold up;push_cast;ring
lemma prod(a:ℝ)(s:ℂ)(v u:ℝ):up a s u*ex s v=ex s (v-DC.depth a u):=by
 unfold up ex;rw[←Complex.exp_add];push_cast;congr 1;ring
lemma fluxB{a u:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(W:X)(h:u∈Ico (0:ℝ) 1):
 ‖flux a s W u‖≤‖W‖*(1-u):=by
 unfold flux tail;rw[←intervalIntegral.integral_const_mul]
 have q:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun v=>up a s u*g a s W v) (a:=u) (b:=1) (C:=‖W‖) (fun v hv=>by
   have vv:=uIoc_subset_uIcc hv;rw[uIcc_of_le h.2.le] at vv
   by_cases e:v=1
   · simp [e,g,atom]
   · have w:v∈Ico (0:ℝ) 1:=⟨h.1.trans vv.1,lt_of_le_of_ne vv.2 e⟩
     rw[g,←mul_assoc,prod,norm_mul,ComplexMode.ext,if_pos w]
     simpa using mul_le_mul (ex_le hs (sub_nonneg.mpr (ComplexMode.depth_mono ha h w vv.1))) (atomB W v) (norm_nonneg _) zero_le_one)
 simpa only [abs_of_nonneg (sub_nonneg.mpr h.2.le)] using q
lemma fluxD{a u:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(W:X)(h:u∈Ico (0:ℝ) 1):
 HasDerivAt (flux a s W) (2*s/(Planar.f a u:ℂ)*flux a s W u-DC.lift W u) u:=by
 have d:HasDerivAt (tail a s W) (-(g a s W u)) u:=by
   apply intervalIntegral.integral_hasDerivAt_left (gi ha hs W ..) (gM ha s W).stronglyMeasurable.stronglyMeasurableAtFilter
   have t:=extC ha h;have b:=atomC W h.2.ne;unfold g ex;fun_prop
 apply ((upD ha s h).fun_mul d).congr_deriv
 have e:=prod a s (DC.depth a u) u
 rw[sub_self,show ex s 0=1 by simp[ex] ] at e
 unfold flux g;rw[ComplexMode.ext,if_pos h,atom,if_neg h.2.ne]
 linear_combination (norm:=ring) -(DC.lift W u)*e
end AdS4CFT3.Planar.Hor.RN.Kernel
