import AdS4CFT3.MellinMixedKKSixMomentOpticalLaw
import AdS4CFT3.MellinMixedKKFiveDataDetector
/-!
# Physical detector width obtained from a six-moment angular scan

The resolvent interval is not itself a measured KK probability. Restore
the physical x⁶√(1−x²) phase weight and the absolute 11D flux factor
224/(5π) before integrating. Exact cancellation of the two rational
rules leaves only a sixth-order endpoint remainder, whose integrated
width is at most 16/(3128125 π).
-/
namespace AdS4CFT3.MellinMixedKKSixMomentChargeWidth
open Real Set MeasureTheory
open scoped Interval
open MellinMixedKKAllEdgeOrders (q y)
open MellinMixedKKPhysicalChargeDensity (K K_pos physical physical_ratio y_bounds)
open MellinMixedKKSixMomentHermite (gNum gDen lNum lDen lower upper gden_pos lden_pos gap)
open MellinMixedKKOpticalBetaRemainder (weight beta)
noncomputable section

def lo (x:ℝ):ℝ:=K*x^6*y x*gNum x/(5*gDen x)
def hi (x:ℝ):ℝ:=K*x^5*y x*lNum x/(105*(x+1)*lDen x)
def factor:ℝ:=4*K/(21*25*65)
def audit (x:ℝ):ℝ:=factor*(weight 3 6 x-weight 4 6 x/2)
def tolerance:ℝ:=16/(3128125*π)

theorem lo_int:IntervalIntegrable lo volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  have A:Continuous (fun x=>K*x^6*y x*gNum x):=by unfold y q gNum;fun_prop
  have B:Continuous (fun x=>5*gDen x):=by unfold gDen;fun_prop
  exact A.continuousOn.div B.continuousOn (fun x hx=>by change 5*gDen x≠0;positivity [gden_pos hx.1])

theorem hi_int:IntervalIntegrable hi volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  have A:Continuous (fun x=>K*x^5*y x*lNum x):=by unfold y q lNum;fun_prop
  have B:Continuous (fun x=>105*(x+1)*lDen x):=by unfold lDen;fun_prop
  exact A.continuousOn.div B.continuousOn (fun x hx=>by
    change 105*(x+1)*lDen x≠0;positivity [hx.1,lden_pos hx.1])

theorem restore {x:ℝ} (xp:0<x):
    lo x=K*x^6*y x*lower x ∧ hi x=K*x^6*y x*upper x :=by
  constructor
  · unfold lo lower;ring
  · unfold hi upper;field_simp [xp.ne',(lden_pos xp.le).ne',show x+1≠0 by positivity] <;> ring

theorem contains {x:ℝ} (hx:x∈Icc (0:ℝ) 1):
    0≤lo x ∧ lo x≤physical x ∧ physical x≤hi x :=by
  have poslo:0≤lo x:=by unfold lo gNum;positivity [K_pos,hx.1,(y_bounds x).1,gden_pos hx.1]
  refine ⟨poslo,?_⟩
  obtain ⟨z,h⟩:=hx
  rcases z.eq_or_lt with rfl|xp
  · simp [lo,physical,hi]
  rcases h.eq_or_lt with rfl|xu
  · have Y:y 1=0:=by norm_num [y,q]
    simp [lo,physical,hi,Y]
  rw [(restore xp).1,(restore xp).2,physical_ratio xp xu]
  have R:=MellinMixedKKSixMomentOpticalLaw.resolved xp xu
  have z:0≤K*x^6*y x:=by positivity [K_pos,(y_bounds x).1]
  exact ⟨mul_le_mul_of_nonneg_left R.1 z,mul_le_mul_of_nonneg_left R.2 z⟩

theorem one_charge {x:ℝ} (xp:0<x):
    hi x-lo x=4*K*x^5*(1-x)^6*y x/(21*(x+1)*lDen x*gDen x) :=by
  rw [(restore xp).1,(restore xp).2,←mul_sub,MellinMixedKKSixMomentHermite.exact_gap xp]
  unfold gap
  field_simp [xp.ne',(lden_pos xp.le).ne',(gden_pos xp.le).ne',show x+1≠0 by positivity] <;> ring

theorem coercive {x:ℝ} (hp:0≤x):25*x≤lDen x ∧ 65*x≤gDen x :=by
  unfold lDen gDen
  constructor
  · nlinarith only [sq_nonneg (34*x-11)]
  · nlinarith only [sq_nonneg (222*x-29),pow_nonneg hp 3]

theorem rational_cap {x:ℝ} (xp:0<x) (xu:x≤1):x^2*y x/((1+x)*lDen x*gDen x)≤(1-x/2)/(25*65):=by
  obtain ⟨la,ga⟩:=coercive xp.le
  have M:=mul_le_mul la ga (by positivity:0≤65*x) (lden_pos xp.le).le
  have fac:1≤(1-x/2)*(1+x):=by nlinarith [mul_nonneg xp.le (sub_nonneg.mpr xu)]
  have E:25*x*(65*x)≤(1-x/2)*(1+x)*(lDen x*gDen x):=
    M.trans (le_mul_of_one_le_left (mul_nonneg (lden_pos xp.le).le (gden_pos xp.le).le) fac)
  have Y:=mul_le_of_le_one_right (sq_nonneg x) (y_bounds x).2
  apply (div_le_div_iff₀ (by positivity [lden_pos xp.le,gden_pos xp.le]) (by norm_num)).2
  nlinarith only [E,Y]

theorem cap {x:ℝ} (hx:x∈Icc (0:ℝ) 1):hi x-lo x≤audit x :=by
  rcases hx.1.eq_or_lt with rfl|xp
  · simp [lo,hi,audit,weight]
  have M:0≤4*K*x^3*(1-x)^6/21:=by positivity [K_pos]
  calc
    _=4*K*x^3*(1-x)^6/21*(x^2*y x/((1+x)*lDen x*gDen x)) :=by
      rw [one_charge xp];rw [add_comm (1:ℝ) x]
      field_simp [(lden_pos xp.le).ne',(gden_pos xp.le).ne',show x+1≠0 by positivity] <;> ring
    _≤_:=mul_le_mul_of_nonneg_left (rational_cap xp hx.2) M
    _=audit x:=by unfold audit factor weight;ring

theorem beta_pair:beta 3 6=1/840 ∧ beta 4 6=1/2310 :=by
  constructor <;>
    norm_num [MellinMixedKKOpticalBetaRemainder.recurrence,MellinMixedKKOpticalBetaRemainder.zero_row]

theorem integrated:(∫x in (0:ℝ)..1,hi x)-(∫x in (0:ℝ)..1,lo x)≤tolerance :=by
  have A:=MellinMixedKKOpticalBetaRemainder.integrable 3 6 0 1
  have B:=MellinMixedKKOpticalBetaRemainder.integrable 4 6 0 1
  have auditInt:IntervalIntegrable audit volume 0 1:=(A.sub (B.div_const 2)).const_mul _
  have M:=intervalIntegral.integral_mono_on zero_le_one (hi_int.sub lo_int) auditInt (fun _ e=>cap e)
  rw [←intervalIntegral.integral_sub hi_int lo_int]
  refine M.trans_eq ?_
  unfold audit
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub A (B.div_const 2),intervalIntegral.integral_div]
  change factor*(beta 3 6-beta 4 6/2)=tolerance
  rw [beta_pair.1,beta_pair.2];unfold factor K tolerance;ring

#print axioms contains
#print axioms integrated
end
end AdS4CFT3.MellinMixedKKSixMomentChargeWidth
