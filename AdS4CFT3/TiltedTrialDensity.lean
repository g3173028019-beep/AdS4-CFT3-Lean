import AdS4CFT3.TiltedCoerciveTent
import AdS4CFT3.QuantumTrial

/-! # Asymmetric product trial density for the tilted canonical integral
A two-slope change of variable transports the proven symmetric
normalization, weighted trap moment, and L² mass. -/
noncomputable section
namespace AdS4CFT3.MassGas.Tilt
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Set Filter
open scoped Topology

lemma trap_cont (w:ℝ) : Continuous (trap w) := by
  unfold trap;fun_prop
lemma folded (w x:ℝ) (hw:|w|<1) :
    trap w x=if x≤0 then |leftSlope w*x| else |rightSlope w*x| := by
  have h:=slopes hw;split_ifs with hx
  · rw [trap_left hx,abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h.1.le hx)]
  · rw [trap_right (le_of_not_ge hx),abs_of_nonneg (mul_nonneg h.2.1.le (le_of_not_ge hx))]

lemma half_even {f:ℝ→ℝ} (h:∀x,f |x|=f x) :
    (∫x in Ioi (0:ℝ),f x)=(∫x,f x)/2 := by
  have hh:=integral_comp_abs (f:=f);simp_rw [h] at hh;linarith
lemma fold_transport {f:ℝ→ℝ} {w:ℝ} (hw:|w|<1) (he:∀x,f |x|=f x) (hi:Integrable f) :
    Integrable (fun t=>f (trap w t)) ∧ (∫t,f (trap w t))=(∫t,f t)/gap w := by
  let L:=leftSlope w;let R:=rightSlope w
  have hs:=slopes hw;have hl:0<L:=hs.1;have hr:0<R:=hs.2.1
  have hL:=((integrable_comp_mul_left_iff f (R:=L) hl.ne').mpr hi)
  have hR:=((integrable_comp_mul_left_iff f (R:=R) hr.ne').mpr hi)
  have hlI:=hL.indicator measurableSet_Iic (s:=Iic 0)
  have hrI:=hR.indicator measurableSet_Ioi (s:=Ioi 0)
  have hf : (fun t=>f (trap w t))=(Iic 0).indicator (fun t:ℝ=>f (L*t))+(Ioi 0).indicator (fun t:ℝ=>f (R*t)) := by
    funext t;rw [folded w t hw];by_cases h:t≤0
    · rw [if_pos h,he,Pi.add_apply,Set.indicator_of_mem (show t∈Iic 0 from h),Set.indicator_of_notMem (show t∉Ioi 0 from not_lt.mpr h),add_zero]
    · rw [if_neg h,he,Pi.add_apply,Set.indicator_of_notMem (show t∉Iic 0 from h),Set.indicator_of_mem (show t∈Ioi 0 from lt_of_not_ge h),zero_add]
  rw [hf];refine ⟨hlI.add hrI,?_⟩
  change (∫t:ℝ,(Iic 0).indicator (fun x:ℝ=>f (L*x)) t+(Ioi 0).indicator (fun x:ℝ=>f (R*x)) t)=_
  rw [integral_add hlI hrI,integral_indicator measurableSet_Iic,integral_indicator measurableSet_Ioi]
  have half (c:ℝ) (hc:0<c) : (∫t in Ioi (0:ℝ),f (c*t))=(∫t,f t)/(2*c) := by
    rw [half_even (f:=fun x=>f (c*x)) (fun x=>by rw [←abs_of_pos hc,←abs_mul,he,abs_of_pos hc]),
      Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hc),smul_eq_mul];ring
  have hleft : (∫t in Iic (0:ℝ),f (L*t))=(∫t in Ioi (0:ℝ),f (L*t)) := by
    have HH := integral_comp_neg_Ioi 0 (fun t=>f (L*t))
    have he' (x:ℝ) : f (-x)=f x := by rw [←he (-x),abs_neg,he]
    simpa only [neg_zero,mul_neg,he'] using HH.symm
  rw [hleft,half L hl,half R hr]
  have hh:= (slopes_id hw).2
  change 1/L+1/R=2/gap w at hh
  linear_combination ((∫t,f t)/2)*hh

def density (w A t:ℝ) := gap w*trial A (trap w t)
lemma trial_abs (A x:ℝ) : trial A |x|=trial A x := by simp [trial,tent]
lemma rho_cont (w A:ℝ) : Continuous (density w A) :=
  continuous_const.mul ((trial_continuous A).comp (trap_cont w))
lemma rho_nonneg {w:ℝ} (hw:|w|<1) (A t:ℝ) : 0≤density w A t := mul_nonneg (slopes hw).2.2.le (trial_nonneg _ _)
lemma rho_le_one {w A:ℝ} (hw:|w|<1) (hA:1≤A) (t:ℝ) : density w A t≤1 := by
  have hgap : gap w≤1 := by unfold gap;nlinarith [sq_nonneg w]
  exact (mul_le_mul_of_nonneg_right hgap (trial_nonneg _ _)).trans (by simpa using trial_le_one hA (trap w t))
lemma rho_mass {w A:ℝ} (hw:|w|<1) (hA:0<A) :
    Integrable (density w A) ∧ (∫t,density w A t)=1 := by
  have H:=fold_transport hw (trial_abs A) (trial_integrable hA)
  refine ⟨H.1.const_mul _,?_⟩;simp only [density,integral_const_mul,H.2,trial_mass hA];field_simp [(slopes hw).2.2.ne']
lemma rho_moment {w A:ℝ} (hw:|w|<1) (hA:0<A) :
    Integrable (fun t=>trap w t*density w A t) ∧ (∫t,trap w t*density w A t)=A/3 := by
  let f (t:ℝ):= |t| *trial A t
  have H:=fold_transport (f:=f) hw (fun t=>by simp [f,trial_abs]) (trial_moment_integrable hA)
  have he (t:ℝ) : trap w t*density w A t=gap w*f (trap w t) := by
    dsimp only [f];rw [density,abs_of_nonneg (trap_nonneg hw.le t)];ring
  simp_rw [he]; refine ⟨H.1.const_mul _,?_⟩
  rw [integral_const_mul,H.2];change gap w*((∫t,|t| *trial A t)/gap w)=_
  rw [trial_moment hA];field_simp [(slopes hw).2.2.ne']
lemma rho_square {w A:ℝ} (hw:|w|<1) (hA:0<A) :
    Integrable (fun t=>density w A t^2) ∧ (∫t,density w A t^2)=gap w*(2/(3*A)) := by
  let f (t:ℝ):=trial A t^2
  have H:=fold_transport (f:=f) hw (fun t=>by simp [f,trial_abs]) (trial_square_integrable hA)
  have he (t:ℝ) : density w A t^2=(gap w)^2*f (trap w t) := by rw [density,mul_pow]
  simp_rw [he];refine ⟨H.1.const_mul _,?_⟩;rw [integral_const_mul,H.2]
  change gap w^2*((∫t,trial A t^2)/gap w)=_
  rw [trial_square hA];field_simp [(slopes hw).2.2.ne'] <;> ring

end AdS4CFT3.MassGas.Tilt
