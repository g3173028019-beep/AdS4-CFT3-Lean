import AdS4CFT3.MellinMixedKKRadauChargeBracket
import AdS4CFT3.MellinMixedKKNormalizedDetectorBound
/-!
# Five limiting edge data enclose every measured charge probability

Both envelopes are regular densities, including at x=0 where the bare
upper ratio has a pole. Any detector efficiency in [0,1] inherits a
certified interval of width <1/120000. The midpoint consequently has
absolute error <1/240000, without observing inside any individual bin.
The probability one is the genuine mixed eleven-dimensional cut; the
midpoint is an unnormalized estimator, not another probability law.
-/
namespace AdS4CFT3.MellinMixedKKFiveDataDetector
open Real Set MeasureTheory
open scoped Interval
open MellinMixedKKAllEdgeOrders (y q ratio)
open MellinMixedKKPhysicalChargeDensity (physical physical_integrable K K_pos y_cont y_bounds physical_ratio)
open MellinMixedKKRadauChargeBracket (lower upper lNum lDen uNum uDen lower_den_pos upper_den_pos)
open MellinMixedKKOpticalBetaRemainder (weight beta)
open MellinMixedKKPhysicalDetectors (Response observe response_band)
noncomputable section

def lo (x:ℝ):ℝ:=K*x^6*y x*lNum x/(15*(1+x)*lDen x)
def hi (x:ℝ):ℝ:=K*x^5*y x*uNum x/(15*uDen x)
def C:ℝ:=4*K/(15*18*41)
def audit (x:ℝ):ℝ:=C*(weight 3 5 x-weight 4 5 x/2)
def tol:ℝ:=32/(1245375*π)

theorem restore (x:ℝ):lo x=K*x^6*y x*lower x := by unfold lo lower;ring
theorem restore_upper (x:ℝ) (nz:x≠0):hi x=K*x^6*y x*upper x := by
  unfold hi upper
  rw [mul_div_assoc']
  by_cases a:uDen x=0
  · simp [a]
  · field_simp [a,nz]

theorem lo_int:IntervalIntegrable lo volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  have numerator:Continuous (fun x=>K*x^6*y x*lNum x):=by unfold lNum y q;fun_prop
  have denominator:Continuous (fun x=>15*(1+x)*lDen x):=by unfold lDen;fun_prop
  exact numerator.continuousOn.div denominator.continuousOn (fun x hx=>by
    change (15:ℝ)*(1+x)*lDen x≠0;positivity [hx.1,lower_den_pos hx.1])

theorem hi_int:IntervalIntegrable hi volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  have numerator:Continuous (fun x=>K*x^5*y x*uNum x):=by unfold uNum y q;fun_prop
  have denominator:Continuous (fun x=>15*uDen x):=by unfold uDen;fun_prop
  exact numerator.continuousOn.div denominator.continuousOn (fun x hx=>by
    change (15:ℝ)*uDen x≠0;positivity [upper_den_pos hx.1])

theorem contains {x:ℝ} (hx:x∈Set.Icc (0:ℝ) 1):lo x≤physical x ∧ physical x≤hi x := by
  obtain ⟨xl,xr⟩:=hx
  rcases xl.eq_or_lt with rfl|xp
  · simp [lo,hi,physical]
  rcases xr.eq_or_lt with rfl|xu
  · have Y:y 1=0:=by norm_num [y,q]
    simp [lo,hi,physical,Y]
  rw [restore,restore_upper x xp.ne',physical_ratio xp xu]
  have c:0≤K*x^6*y x:=by positivity [K_pos,(y_bounds x).1]
  have e:=MellinMixedKKRadauChargeBracket.bracket xp xu
  exact ⟨mul_le_mul_of_nonneg_left e.1 c,mul_le_mul_of_nonneg_left e.2 c⟩

theorem band_exact {x:ℝ} (xp:0<x):
    hi x-lo x=4*K*x^5*(1-x)^5*y x/(15*(1+x)*uDen x*lDen x) := by
  rw [restore,restore_upper x xp.ne',←mul_sub,MellinMixedKKRadauChargeBracket.gap_exact xp]
  unfold MellinMixedKKRadauChargeBracket.gap
  field_simp [xp.ne',(lower_den_pos xp.le).ne',(upper_den_pos xp.le).ne',show 1+x≠0 by positivity]

theorem rational_cap {x:ℝ} (xp:0<x) (xu:x≤1):
    x^2*y x/((1+x)*uDen x*lDen x) ≤ (1-x/2)/(18*41) := by
  obtain ⟨ua,la⟩:=MellinMixedKKRadauChargeBracket.coercive x
  have mult:=mul_le_mul ua la (by positivity : 0≤41*x) (upper_den_pos xp.le).le
  have h0:0≤1-x/2:=by linarith
  have e:1≤(1-x/2)*(1+x):=by nlinarith [mul_nonneg xp.le (sub_nonneg.mpr xu)]
  have e':(18*x)*(41*x)≤(1-x/2)*(1+x)*(uDen x*lDen x):=
    mult.trans (le_mul_of_one_le_left (mul_nonneg (upper_den_pos xp.le).le (lower_den_pos xp.le).le) e)
  have y':=mul_le_of_le_one_right (sq_nonneg x) (y_bounds x).2
  apply (div_le_div_iff₀ (by positivity [lower_den_pos xp.le,upper_den_pos xp.le]) (by norm_num)).2
  nlinarith only [e',y']

theorem cap {x:ℝ} (hx:x∈Set.Icc (0:ℝ) 1):hi x-lo x≤audit x := by
  rcases hx.1.eq_or_lt with rfl|xp
  · simp [lo,hi,audit,weight]
  have P:0≤4*K*x^3*(1-x)^5/15:=by positivity [K_pos,sub_nonneg.mpr hx.2]
  calc
    _ = 4*K*x^3*(1-x)^5/15*(x^2*y x/((1+x)*uDen x*lDen x)) := by
      rw [band_exact xp]
      field_simp [(upper_den_pos xp.le).ne',(lower_den_pos xp.le).ne',show 1+x≠0 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left (rational_cap xp hx.2) P
    _ = _ := by unfold audit weight C;ring

theorem beta_pair:beta 3 5=1/504 ∧ beta 4 5=1/1260 := by
  constructor
  · rw [MellinMixedKKOpticalBetaRemainder.recurrence 2,MellinMixedKKOpticalBetaRemainder.recurrence 1,
      MellinMixedKKOpticalBetaRemainder.recurrence 0,MellinMixedKKOpticalBetaRemainder.zero_row];norm_num
  · rw [MellinMixedKKOpticalBetaRemainder.recurrence 3,MellinMixedKKOpticalBetaRemainder.recurrence 2,
      MellinMixedKKOpticalBetaRemainder.recurrence 1,MellinMixedKKOpticalBetaRemainder.recurrence 0,
      MellinMixedKKOpticalBetaRemainder.zero_row];norm_num

theorem audit_int:IntervalIntegrable audit volume 0 1:=
  ((MellinMixedKKOpticalBetaRemainder.integrable 3 5 0 1).sub
    ((MellinMixedKKOpticalBetaRemainder.integrable 4 5 0 1).div_const 2)).const_mul C

theorem integral_cap:(∫x in (0:ℝ)..1,hi x)-(∫x in (0:ℝ)..1,lo x)≤tol := by
  have M:=intervalIntegral.integral_mono_on zero_le_one (hi_int.sub lo_int) audit_int (fun _ hx=>cap hx)
  have G:(∫x in (0:ℝ)..1,audit x)=tol := by
    unfold audit
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (MellinMixedKKOpticalBetaRemainder.integrable 3 5 0 1)
      ((MellinMixedKKOpticalBetaRemainder.integrable 4 5 0 1).div_const 2),intervalIntegral.integral_div]
    change C*(beta 3 5-beta 4 5/2)=tol
    rw [beta_pair.1,beta_pair.2];unfold C K tol;ring
  rw [←intervalIntegral.integral_sub hi_int lo_int]
  exact M.trans_eq G

theorem tolerance:tol<1/120000 := by
  unfold tol;apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2;linarith [Real.pi_gt_d2]

/-- Measured selections, including arbitrarily complicated sets of
charge windows, inherit the *same* enclosure width. -/
theorem every_detector (F:Response):
    observe F lo 0 1≤observe F physical 0 1 ∧ observe F physical 0 1≤observe F hi 0 1 ∧
    observe F hi 0 1-observe F lo 0 1≤tol := by
  have L:=response_band F le_rfl zero_le_one le_rfl (physical_integrable ..) lo_int
    (fun x h=>sub_nonneg.mpr (contains h).1)
  have U:=response_band F le_rfl zero_le_one le_rfl hi_int (physical_integrable ..)
    (fun x h=>sub_nonneg.mpr (contains h).2)
  have W:=response_band F le_rfl zero_le_one le_rfl hi_int lo_int
    (fun x h=>sub_nonneg.mpr ((contains h).1.trans (contains h).2))
  exact ⟨sub_nonneg.mp L.1,sub_nonneg.mp U.1,W.2.trans integral_cap⟩

def midpoint (F:Response):ℝ:=(observe F lo 0 1+observe F hi 0 1)/2

theorem midpoint_error (F:Response):|midpoint F-observe F physical 0 1|≤tol/2 := by
  unfold midpoint;obtain ⟨L,U,W⟩:=every_detector F
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem every_event {s:Set ℝ} (hs:MeasurableSet s) :
    |midpoint (MellinMixedKKPhysicalDetectors.selection s hs)-
      observe (MellinMixedKKPhysicalDetectors.selection s hs) physical 0 1|<1/240000 := by
  apply (midpoint_error _).trans_lt;linarith [tolerance]

#print axioms every_detector
#print axioms every_event
end
end AdS4CFT3.MellinMixedKKFiveDataDetector
