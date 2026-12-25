import AdS4CFT3.MellinMixedKKSevenRadauEnvelope
import AdS4CFT3.MellinMixedKKSixMomentOpticalLaw
import AdS4CFT3.MellinMixedKKOpticalBetaRemainder
/-!
# Seven angular inputs: an absolute physical 11D charge-density resolution

Returning from angular resolvents to measured x charge restores the
signed-cut normalization 224/(5π) and the x⁶√(1−x²) phase factor. A
coercive cubic-product estimate keeps the soft endpoint integrable
and gives a certified bound more than five times smaller than the
previous six-input detector budget. The independent bulk provides
the seventh input; it is not attributed to an unfinished CFT row.
-/
namespace AdS4CFT3.MellinMixedKKSevenRadauChargeDetector
open Set MeasureTheory Real
open scoped Interval
open MellinMixedKKSevenRadauResolvent (upper lower width a b u v a_pos b_pos)
open MellinMixedKKOpticalMoments (coord moment coord_cont)
open MellinMixedKKSixMomentOpticalLaw (angles physical_support actual_signal)
open MellinMixedKKAllEdgeOrders (q y ratio)
open MellinMixedKKPhysicalChargeDensity (K physical physical_ratio y_bounds K_pos)
open MellinMixedKKOpticalBetaRemainder (weight beta)
open MellinMixedKKSevenMomentCone (seven data)
noncomputable section

theorem moments : seven coord angles :=by
  intro i
  have E:(∫t,coord t^(i:ℕ) ∂angles)=moment i :=by unfold angles moment;rw [intervalIntegral.integral_of_le zero_le_one]
  rw [E,←MellinMixedKKPositiveEdgeData.actual_moments]
  obtain ⟨h0,h1,h2,h3,h4,h5⟩:=MellinMixedKKInwardJets.first_six
  have R:=MellinMixedKKPositiveEdgeData.recurrence 5
  norm_num [h5] at R
  have h6:MellinMixedKKInwardJets.jet 6=523/3003:=by linarith only [R]
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

theorem physical_resolvent {x:ℝ} (xp:0<x) (xu:x<1) : lower x≤ratio x/(7/8) ∧ ratio x/(7/8)≤upper x := by
  rw [actual_signal xp xu]
  exact MellinMixedKKSevenRadauEnvelope.enclosure coord_cont.measurable physical_support moments xp xu.le

def lo (x:ℝ):ℝ:=K*x^6*y x*u x/(35*(x+1)*a x)
def hi (x:ℝ):ℝ:=K*x^5*y x*v x/(35*b x)
def factor:ℝ:=4*K/(7*382*164)
def major (x:ℝ):ℝ:=factor*(weight 2 7 x-weight 3 7 x/2)
def budget:ℝ:=19/(19381725*π)

theorem lo_int : IntervalIntegrable lo volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  have A:Continuous (fun x=>K*x^6*y x*u x):=by unfold y q u;fun_prop
  have B:Continuous (fun x=>35*(x+1)*a x):=by unfold a;fun_prop
  exact A.continuousOn.div B.continuousOn (fun x h=>by change 35*(x+1)*a x≠0;positivity [a_pos h.1,h.1])
theorem hi_int : IntervalIntegrable hi volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  have A:Continuous (fun x=>K*x^5*y x*v x):=by unfold y q v;fun_prop
  have B:Continuous (fun x=>35*b x):=by unfold b;fun_prop
  exact A.continuousOn.div B.continuousOn (fun x h=>by change 35*b x≠0;positivity [b_pos h.1])

theorem restore {x:ℝ} (xp:0<x) : lo x=K*x^6*y x*lower x ∧ hi x=K*x^6*y x*upper x := by
  constructor
  · unfold lo lower;ring
  · unfold hi upper;field_simp [xp.ne',(b_pos xp.le).ne'] <;> ring

theorem contains {x:ℝ} (hx:x∈Icc (0:ℝ) 1):lo x≤physical x ∧ physical x≤hi x :=by
  rcases hx.1.eq_or_lt with rfl|xp
  · simp [lo,hi,physical]
  rcases hx.2.eq_or_lt with rfl|xu
  · have Y:y 1=0:=by norm_num [y,q]
    simp [lo,hi,physical,Y]
  rw [(restore xp).1,(restore xp).2,physical_ratio xp xu]
  have C:=physical_resolvent xp xu
  have z:0≤K*x^6*y x:=by positivity [K_pos,(y_bounds x).1]
  exact ⟨mul_le_mul_of_nonneg_left C.1 z,mul_le_mul_of_nonneg_left C.2 z⟩

theorem width_at {x:ℝ} (xp:0<x):hi x-lo x=4*K*x^5*(1-x)^7*y x/(7*(x+1)*a x*b x) := by
  rw [(restore xp).1,(restore xp).2,←mul_sub,MellinMixedKKSevenRadauResolvent.exact_width xp]
  unfold width;field_simp [xp.ne',(a_pos xp.le).ne',(b_pos xp.le).ne',show x+1≠0 by positivity] <;> ring

theorem growth {x:ℝ} (hx:0≤x):382*x^2≤a x ∧ 164*x≤b x :=by
  unfold a b
  have P:0≤184*x^2-187*x+48:=by nlinarith only [sq_nonneg (368*x-187)]
  constructor
  · nlinarith only [mul_nonneg hx P]
  · nlinarith only [sq_nonneg (408*x-80),pow_nonneg hx 3]

theorem rational_cap {x:ℝ} (xp:0<x) (xu:x≤1):x^3*y x/((1+x)*a x*b x)≤(1-x/2)/(382*164):=by
  obtain ⟨ga,gb⟩:=growth xp.le
  have M:=mul_le_mul ga gb (by positivity:0≤164*x) (a_pos xp.le).le
  have fac:1≤(1-x/2)*(1+x):=by nlinarith [mul_nonneg xp.le (sub_nonneg.mpr xu)]
  have E:382*x^2*(164*x)≤(1-x/2)*(1+x)*(a x*b x):=
    M.trans (le_mul_of_one_le_left (mul_nonneg (a_pos xp.le).le (b_pos xp.le).le) fac)
  have Y:=mul_le_of_le_one_right (pow_nonneg xp.le 3) (y_bounds x).2
  apply (div_le_div_iff₀ (by positivity [a_pos xp.le,b_pos xp.le]) (by norm_num)).2
  nlinarith only [E,Y]

theorem pointwise {x:ℝ} (hx:x∈Icc (0:ℝ) 1):hi x-lo x≤major x :=by
  rcases hx.1.eq_or_lt with rfl|xp
  · simp [lo,hi,major,weight]
  have pos:0≤4*K*x^2*(1-x)^7/7:=by positivity [K_pos,sub_nonneg.mpr hx.2]
  calc
    _=4*K*x^2*(1-x)^7/7*(x^3*y x/((1+x)*a x*b x)) :=by
      rw [width_at xp,add_comm (1:ℝ) x]
      field_simp [(a_pos xp.le).ne',(b_pos xp.le).ne',show x+1≠0 by positivity] <;> ring
    _≤_:=mul_le_mul_of_nonneg_left (rational_cap xp hx.2) pos
    _=major x:=by unfold major factor weight;ring

theorem beta_pair:beta 2 7=1/360 ∧ beta 3 7=1/1320 :=by
  constructor <;> norm_num [MellinMixedKKOpticalBetaRemainder.recurrence,MellinMixedKKOpticalBetaRemainder.zero_row]
theorem integrated : (∫x in (0:ℝ)..1,hi x)-(∫x in (0:ℝ)..1,lo x)≤budget :=by
  have A:=MellinMixedKKOpticalBetaRemainder.integrable 2 7 0 1
  have B:=MellinMixedKKOpticalBetaRemainder.integrable 3 7 0 1
  have ok:IntervalIntegrable major volume 0 1:=(A.sub (B.div_const 2)).const_mul _
  have H:=intervalIntegral.integral_mono_on zero_le_one (hi_int.sub lo_int) ok (fun _ e=>pointwise e)
  rw [←intervalIntegral.integral_sub hi_int lo_int]
  refine H.trans_eq ?_
  unfold major
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub A (B.div_const 2),intervalIntegral.integral_div]
  change factor*(beta 2 7-beta 3 7/2)=budget
  rw [beta_pair.1,beta_pair.2];unfold factor K budget;ring

theorem fivefold : 5*budget<16/(3128125*π) :=by
  unfold budget
  rw [mul_div_assoc',div_lt_div_iff₀ (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])]
  nlinarith only [Real.pi_pos]
#print axioms contains
#print axioms integrated
end
end AdS4CFT3.MellinMixedKKSevenRadauChargeDetector
