import AdS4CFT3.ScalarDirichletPrinciple
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Bulk Green resolvents throughout the scalar alternate-quantization window.
The second solution is a *convergent integral* constructed from the regular
Schwinger solution. There is no assumed special-function Wronskian. -/
namespace AdS4CFT3.Scalar.BulkWindow
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- Strict interior regular-mode positivity, enough to construct the companion
by reduction of order even when its raw derivative is singular at the UV end. -/
theorem profile_pos {s w:ℝ}(hs:0<s)(hw:0≤w)(z:ℝ):0<altProfile s w z:=by
  let b:=w*z^2
  have hb:0≤b:=mul_nonneg hw (sq_nonneg _)
  let F:=fun u t:ℝ=>t^(s-1)*exp (-t-u/t)
  have P (u t:ℝ)(ht:0<t):0<F u t:=mul_pos (rpow_pos_of_pos ht _) (exp_pos _)
  have P0:(∫t in Ioi 0,F 0 t)=Gamma s:=by rw[Gamma_eq_integral hs];simp[F,mul_comm]
  have I0:=Integrable.of_integral_ne_zero (P0 ▸ (Gamma_pos_of_pos hs).ne')
  have I:IntegrableOn (F b) (Ioi 0):=by
    apply I0.mono' (show Measurable (F b) by unfold F;fun_prop).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    rw[norm_of_nonneg (P b t ht).le];unfold F;simp only[zero_div,sub_zero]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_self _ (div_nonneg hb (show 0<t from ht).le))) (rpow_nonneg (show 0<t from ht).le _)
  change 0<(∫t in Ioi 0,F b t)/Gamma s
  apply div_pos _ (Gamma_pos_of_pos hs);apply (setIntegral_pos_iff_support_of_nonneg_ae _ I).2
  · rw[Set.inter_eq_self_of_subset_right (fun t (ht:t∈Ioi (0:ℝ))=>(P b t ht).ne')];simp
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht using (P b t ht).le

def weight (s z:ℝ):ℝ:=z^(1-2*s)
def flux (s:ℝ)(u:ℝ→ℝ)(z:ℝ):ℝ:=weight s z*deriv u z
def speed (s w z:ℝ):ℝ:=z^(2*s-1)*((altProfile s w z)^2)⁻¹
def path (s w z:ℝ):ℝ:=∫t in (0:ℝ)..z,speed s w t
def companion (s w k z:ℝ):ℝ:=altProfile s w z*(path s w z+k)
def G (s w k z t:ℝ):ℝ:=if z≤t then companion s w k z*altProfile s w t else companion s w k t*altProfile s w z

private theorem pCont {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w):ContinuousOn (altProfile s w) (Ici 0):=by
  intro z hz;rcases eq_or_lt_of_le (show 0≤z from hz) with h|h
  · subst z;exact altProfile_rightContinuous hs hw
  · exact (altProfile_derivative hs ht hw h).continuousAt.continuousWithinAt
private theorem speedI {s w z:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(hz:0≤z):IntervalIntegrable (speed s w) volume 0 z:=by
  have C:=pCont hs ht hw
  apply (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1<2*s-1)).mul_continuousOn
  rw[uIcc_of_le hz];exact ((C.pow 2).inv₀ (fun x _=>(sq_pos_of_pos (profile_pos hs hw.le x)).ne')).mono (fun x hx=>hx.1)
private theorem speedAt {s w z:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(hz:0<z):ContinuousAt (speed s w) z:=
  (continuousAt_rpow_const z _ (Or.inl hz.ne')).mul (((altProfile_derivative hs ht hw hz).continuousAt.pow 2).inv₀ (sq_pos_of_pos (profile_pos hs hw.le z)).ne')
private theorem pathD {s w z:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(hz:0<z):HasDerivAt (path s w) (speed s w z) z:=by
  have P:Measurable (altProfile s w):=(modeProfile_measurable s).comp (show Measurable (fun z:ℝ=>w*z^2) by fun_prop)
  have S:Measurable (speed s w):=by unfold speed;fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (speedI hs ht hw hz.le) S.stronglyMeasurable.stronglyMeasurableAtFilter (speedAt hs ht hw hz)
private theorem pathUV {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w):Tendsto (path s w) (𝓝[>]0) (𝓝 0):=by
  have C:=intervalIntegral.continuousOn_primitive_interval' (speedI hs ht hw (show (0:ℝ)≤1 by norm_num)) left_mem_uIcc
  rw[uIcc_of_le (show (0:ℝ)≤1 by norm_num)] at C
  have H:=C (0:ℝ) (show (0:ℝ)∈Icc 0 1 by simp)
  change Tendsto (path s w) (𝓝[Icc 0 1] 0) (𝓝 (path s w 0)) at H
  rw[nhdsWithin_Icc_eq_nhdsGE (by norm_num : (0:ℝ)<1)] at H
  simpa only[path,intervalIntegral.integral_same] using H.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

private theorem wbalance {z:ℝ}(hz:0<z)(s:ℝ):weight s z*z^(2*s-1)=1:=by unfold weight;rw[←rpow_add hz,show 1-2*s+(2*s-1)=0 by ring,rpow_zero]
private theorem pD {s w z:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(hz:0<z):HasDerivAt (altProfile s w) (deriv (altProfile s w) z) z :=(altProfile_derivative hs ht hw hz).differentiableAt.hasDerivAt
private theorem cD {s w z:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(hz:0<z)(k:ℝ):HasDerivAt (companion s w k)
    (deriv (altProfile s w) z*(path s w z+k)+altProfile s w z*speed s w z) z:=(pD hs ht hw hz).mul ((pathD hs ht hw hz).add_const k)

theorem companion_flux {s w z:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(hz:0<z)(k:ℝ):
    flux s (companion s w k) z=flux s (altProfile s w) z*(path s w z+k)+(altProfile s w z)⁻¹:=by
  unfold flux;rw[(cD hs ht hw hz k).deriv];unfold speed
  have hp:altProfile s w z≠0:=(profile_pos hs hw.le z).ne'
  calc
    _ = weight s z*deriv (altProfile s w) z*(path s w z+k)+(weight s z*z^(2*s-1))*(altProfile s w z*((altProfile s w z)^2)⁻¹) := by ring
    _ = _ :=by rw[wbalance hz];field_simp

/-- Exact weighted Wronskian normalized to unit interior source. -/
theorem wronskian {s w z:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(hz:0<z)(k:ℝ):
    flux s (companion s w k) z*altProfile s w z-companion s w k z*flux s (altProfile s w) z=1:=by
  rw[companion_flux hs ht hw hz];unfold companion;field_simp[(profile_pos hs hw.le z).ne'];ring

/-- The UV companion solves the *same weighted radial KG equation* in the
whole interior; it is not specified by the equation as an input premise. -/
theorem companion_EL {s w z:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(hz:0<z)(k:ℝ):
    HasDerivAt (flux s (companion s w k)) (4*w*weight s z*companion s w k z) z:=by
  have hp:altProfile s w z≠0:=(profile_pos hs hw.le z).ne'
  have H:=( (altProfile_weighted_EL hs ht hw hz).mul ((pathD hs ht hw hz).add_const k)).add ((pD hs ht hw hz).inv hp)
  have e:(flux s (companion s w k))=ᶠ[𝓝 z] fun x=>flux s (altProfile s w) x*(path s w x+k)+(altProfile s w x)⁻¹:=by
    filter_upwards [lt_mem_nhds hz] with t ht';exact companion_flux hs ht hw ht' k
  apply (H.congr_of_eventuallyEq e).congr_deriv
  change 4*w*weight s z*altProfile s w z*(path s w z+k)+flux s (altProfile s w) z*speed s w z+ -deriv (altProfile s w) z/(altProfile s w z)^2=4*w*weight s z*companion s w k z
  unfold flux speed companion
  calc
    _ = 4*w*weight s z*altProfile s w z*(path s w z+k)+(weight s z*z^(2*s-1))*(deriv (altProfile s w) z/(altProfile s w z)^2)+ -deriv (altProfile s w) z/(altProfile s w z)^2:=by ring
    _ = _ :=by rw[wbalance hz];ring

/-- Off-resonance, the free Robin parameter is k=(λₛ+f)⁻¹. The two
simultaneous UV limits exhibit its source and weighted response. -/
theorem companion_UV {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(k:ℝ):
    Tendsto (companion s w k) (𝓝[>]0) (𝓝 k) ∧ Tendsto (flux s (companion s w k)) (𝓝[>]0) (𝓝 (1-dtnWeight s w*k)) := by
  have T:=altProfile_UV hs hw;have B:=pathUV hs ht hw
  have C:=altProfile_UV (show 0<1-s by linarith) hw
  have F:Tendsto (flux s (altProfile s w)) (𝓝[>]0) (𝓝 (-dtnWeight s w)):=by
    have H:=C.const_mul (-dtnWeight s w);rw[mul_one] at H;apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz;unfold flux weight;linear_combination altProfile_flux hs ht hw (show 0<z from hz)
  have P:Tendsto (fun z=>path s w z+k) (𝓝[>]0) (𝓝 k):=by simpa only[zero_add] using B.add_const k
  refine ⟨?_,?_⟩
  · change Tendsto (fun z=>altProfile s w z*(path s w z+k)) (𝓝[>]0) (𝓝 k);simpa only[one_mul] using T.mul P
  have H:=(F.mul P).add (T.inv₀ one_ne_zero);simp only[inv_one] at H
  rw[show 1-dtnWeight s w*k=(-dtnWeight s w)*k+1 by ring]
  apply H.congr';filter_upwards [self_mem_nhdsWithin] with z hz;exact (companion_flux hs ht hw hz k).symm

theorem krein_formula (s w k z t:ℝ):G s w k z t=G s w 0 z t+k*altProfile s w z*altProfile s w t:=by
  unfold G companion;split_ifs <;> ring

/-- The actual two one-sided derivatives of the bulk kernel have weighted
jump −1. Covers both choices Δ±=3/2±s at any 0<s<1. -/
theorem green_jump {s w t:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(hT:0<t)(k:ℝ):
    weight s t*(derivWithin (fun z=>G s w k z t) (Ici t) t-derivWithin (fun z=>G s w k z t) (Iic t) t)= -1:=by
  let A:=altProfile s w;let V:=companion s w k
  have L:EqOn (fun z=>G s w k z t) (fun z=>V z*A t) (Iic t):=fun z hz=>by simp[G,show z≤t from hz,V,A]
  have R:EqOn (fun z=>G s w k z t) (fun z=>V t*A z) (Ici t):=by
    intro z hz;rcases eq_or_lt_of_le (show t≤z from hz) with rfl|h
    · simp[G,V,A]
    · simp[G,not_le.mpr h,V,A]
  have hV:HasDerivAt V (deriv V t) t:=(cD hs ht hw hT k).differentiableAt.hasDerivAt
  have hL:=(hV.mul_const (A t)).hasDerivWithinAt.congr L (L (show t∈Iic t by simp))
  have hR:=((pD hs ht hw hT).const_mul (V t)).hasDerivWithinAt.congr R (R (show t∈Ici t by simp))
  rw[hL.derivWithin (uniqueDiffWithinAt_Iic _),hR.derivWithin (uniqueDiffWithinAt_Ici _)]
  have W:=wronskian hs ht hw hT k;change weight s t*deriv V t*A t-V t*(weight s t*deriv A t)=1 at W;linear_combination -W

/-- Both UV limits of the actual two-point bulk kernel. The derivative here is
in the original bulk radial argument of G, rather than a formal slope label. -/
theorem green_UV {s w t:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(hT:0<t)(k:ℝ):
    Tendsto (fun z=>G s w k z t) (𝓝[>]0) (𝓝 (k*altProfile s w t)) ∧
    Tendsto (flux s (fun z=>G s w k z t)) (𝓝[>]0) (𝓝 ((1-dtnWeight s w*k)*altProfile s w t)) := by
  obtain ⟨V,D⟩:=companion_UV hs ht hw k
  have N:∀ᶠz in 𝓝[>](0:ℝ),z<t:=eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hT)
  constructor
  · apply (V.mul_const (altProfile s w t)).congr';filter_upwards [N] with z hz;simp[G,hz.le]
  · apply (D.mul_const (altProfile s w t)).congr';filter_upwards [self_mem_nhdsWithin,N] with z hz hb
    have he:(fun z=>G s w k z t)=ᶠ[𝓝 z] fun x=>companion s w k x*altProfile s w t:=by
      filter_upwards [gt_mem_nhds hb] with x hx;simp[G,hx.le]
    have d:=((cD hs ht hw (show 0<z from hz) k).differentiableAt.hasDerivAt.mul_const (altProfile s w t)).deriv
    unfold flux;rw[he.deriv_eq,d];ring

def robin (s w f z t:ℝ):ℝ:=G s w (dtnWeight s w+f)⁻¹ z t

theorem robin_trace {s w t:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(hT:0<t)(f:ℝ)(hf:dtnWeight s w+f≠0):
    robin s w f 0 t=altProfile s w t/(dtnWeight s w+f) ∧
    Tendsto (flux s (fun z=>robin s w f z t)) (𝓝[>]0) (𝓝 (f*robin s w f 0 t)) :=by
  have X:robin s w f 0 t=altProfile s w t/(dtnWeight s w+f):=by
    simp[robin,G,hT.le,companion,altProfile_at_zero hs,path,div_eq_inv_mul]
  refine ⟨X,?_⟩;rw[X,show f*(altProfile s w t/(dtnWeight s w+f))=(1-dtnWeight s w*(dtnWeight s w+f)⁻¹)*altProfile s w t by field_simp[hf];ring]
  exact (green_UV hs ht hw hT (dtnWeight s w+f)⁻¹).2

theorem robin_IR {s w t:ℝ}(hs:0<s)(hw:0<w)(f:ℝ):Tendsto (fun z=>robin s w f z t) atTop (𝓝 0):=by
  have H:=(altProfile_IR hs hw).const_mul (companion s w (dtnWeight s w+f)⁻¹ t)
  rw[mul_zero] at H;apply H.congr';filter_upwards [eventually_gt_atTop t] with z hz;simp[robin,G,not_le.mpr hz]

/-- Infinitesimal holographic resolvent identity, with both radial insertions at
arbitrary finite depth. It holds independently of the sign of f away from poles. -/
theorem robin_f_derivative {s w f:ℝ}(hf:dtnWeight s w+f≠0)(z t:ℝ):HasDerivAt (fun g=>robin s w g z t)
    (-((dtnWeight s w+f)⁻¹*altProfile s w z)*((dtnWeight s w+f)⁻¹*altProfile s w t)) f:=by
  have D:=(((((hasDerivAt_id f).const_add (dtnWeight s w)).inv hf).mul_const (altProfile s w z)).mul_const (altProfile s w t)).const_add (G s w 0 z t)
  change HasDerivAt (fun g=>G s w (dtnWeight s w+g)⁻¹ z t) _ f
  have H:(fun g:ℝ=>G s w (dtnWeight s w+g)⁻¹ z t)=fun g=>G s w 0 z t+(dtnWeight s w+g)⁻¹*altProfile s w z*altProfile s w t:=funext fun g=>krein_formula ..
  rw[H]
  apply D.congr_deriv;simp only[id_eq];field_simp[hf]

#print axioms companion_EL
#print axioms companion_UV
#print axioms green_jump
end
end AdS4CFT3.Scalar.BulkWindow
