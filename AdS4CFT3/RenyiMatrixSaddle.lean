import AdS4CFT3.RenyiSaddle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # A global ABJM branched-sphere continuum saddle, without assuming its value
In units x=A s, ρ(x)=d(s)/A, y(x)=(π/2)v(s), the physical vectorlike
ABJM principal branch is |v|≤1. The localized continuum functional,
not its extremal value, is the field-theory interface. -/
noncomputable section
namespace AdS4CFT3.Renyi.Matrix
open Real Filter Set MeasureTheory
open scoped Topology
def localAction(s d v:ℝ):=s*d*v+d^2*(1-v^2)
def band:Set ℝ:=Icc (-1) 1
def density(s:ℝ):=band.indicator (fun _=>1/2:ℝ→ℝ) s
def clip(s:ℝ):=max (-1) (min 1 s)
def energy(s:ℝ):=localAction s (density s) (clip s)
lemma clip_mem(s:ℝ):|clip s|≤1:=abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left ..)⟩
lemma clip_inside {s:ℝ}(hs:s∈band):clip s=s:=by unfold clip;rw [min_eq_right hs.2,max_eq_right hs.1]
lemma rho_inside {s:ℝ}(hs:s∈band):density s=1/2:=indicator_of_mem hs _
lemma rho_outside {s:ℝ}(hs:s∉band):density s=0:=indicator_of_notMem hs _
lemma phase_max (s v:ℝ):localAction s (density s) v≤energy s:=by
  unfold energy;by_cases hs:s∈band
  · rw [rho_inside hs,clip_inside hs];unfold localAction;nlinarith only [sq_nonneg (v-s)]
  · rw [rho_outside hs];simp [localAction]
lemma density_min (s d:ℝ)(hd:0≤d):energy s-density s≤localAction s d (clip s)-d:=by
  unfold energy;by_cases hs:s∈band
  · rw [rho_inside hs,clip_inside hs];unfold localAction
    have h1:0≤1-s^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (show 0≤1+s by linarith [hs.1])]
    nlinarith only [mul_nonneg h1 (sq_nonneg (d-1/2))]
  · rw [rho_outside hs];change ¬ (-1≤s ∧ s≤1) at hs
    by_cases hl:s< -1
    · have hc:clip s= -1:=by unfold clip;rw [min_eq_right (by linarith),max_eq_left hl.le]
      rw [hc];unfold localAction;nlinarith only [mul_nonneg hd (show 0≤ -1-s by linarith)]
    · have hr:1<s:=lt_of_not_ge (fun h=>hs ⟨le_of_not_gt hl,h⟩)
      have hc:clip s=1:=by unfold clip;rw [min_eq_left hr.le,max_eq_right (by norm_num)]
      rw [hc];unfold localAction;nlinarith only [mul_nonneg hd (sub_nonneg.mpr hr.le)]
lemma energy_indicator:energy=band.indicator (fun s:ℝ=>(1+s^2)/4):=by
  funext s;by_cases hs:s∈band
  · rw [energy,rho_inside hs,clip_inside hs,indicator_of_mem hs];unfold localAction;ring
  · rw [energy,rho_outside hs,indicator_of_notMem hs];simp [localAction]
lemma density_int:Integrable density:=by unfold density band;exact (continuous_const (y:= (1:ℝ)/2)).integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma energy_int:Integrable energy:=by rw [energy_indicator];unfold band;exact (show Continuous (fun s:ℝ=>(1+s^2)/4) by fun_prop).integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma seed_mass:(∫s:ℝ,density s)=1:=by
  unfold density band;rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num)]
  norm_num
lemma seed_energy:(∫s:ℝ,energy s)=2/3:=by
  rw [energy_indicator];unfold band
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num)]
  have hd(s:ℝ):HasDerivAt (fun x:ℝ=>x/4+x^3/12) ((1+s^2)/4) s:=by
    apply (((hasDerivAt_id' s).div_const 4).fun_add (((hasDerivAt_id' s).fun_pow 3).div_const 12)).congr_deriv;push_cast;ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) ((show Continuous (fun s:ℝ=>(1+s^2)/4) by fun_prop).intervalIntegrable ..)];norm_num
/-- min in the eigenvalue density, max in the phase; no uniqueness is presupposed. -/
theorem global_saddle (d v:ℝ→ℝ)(hd:∀s,0≤d s)(hi:Integrable d)(hm:(∫s,d s)=1)
    (iv:Integrable (fun s=>localAction s (density s) (v s)))
    (id:Integrable (fun s=>localAction s (d s) (clip s))):
    (∫s,localAction s (density s) (v s))≤2/3 ∧ 2/3≤∫s,localAction s (d s) (clip s):=by
  refine ⟨(integral_mono iv energy_int (fun s=>phase_max s (v s))).trans_eq seed_energy,?_⟩
  have H:=integral_mono (energy_int.sub density_int) (id.sub hi) (fun s=>density_min s (d s) (hd s))
  change (∫s:ℝ,energy s-density s)≤(∫s:ℝ,localAction s (d s) (clip s)-d s) at H
  simp only [integral_sub energy_int density_int,integral_sub id hi,seed_energy,seed_mass,hm] at H;linarith
end AdS4CFT3.Renyi.Matrix
