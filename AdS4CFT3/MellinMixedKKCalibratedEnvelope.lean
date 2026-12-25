import AdS4CFT3.MellinMixedKKSixMomentChargeWidth
import AdS4CFT3.MellinMixedKKDetectorNormalization
/-!
# Calibrating a finite-data envelope to the measured optical unit mass

This lemma applies to any KK charge scan giving physical probability
envelopes, including the six-moment Gauss–Lobatto data. It does not
require the inaccessible target density to choose a shape parameter:
only independently known unit mass and the two measured-envelope
integrals enter. Error on every Borel efficiency is at most a quarter
of their integrated separation.
-/
namespace AdS4CFT3.MellinMixedKKCalibratedEnvelope
open Real Set MeasureTheory
open scoped Interval
open MellinMixedKKPhysicalDetectors (Response observe response_band)
open MellinMixedKKPhysicalChargeDensity (physical physical_integrable)
noncomputable section

structure Tube where
  lo:ℝ→ℝ
  hi:ℝ→ℝ
  lower_int:IntervalIntegrable lo volume 0 1
  upper_int:IntervalIntegrable hi volume 0 1
  enclosed:∀x∈Icc (0:ℝ) 1,0≤lo x ∧ lo x≤physical x ∧ physical x≤hi x

namespace Tube
variable (T:Tube)
def L:ℝ:=∫x in (0:ℝ)..1,T.lo x
def U:ℝ:=∫x in (0:ℝ)..1,T.hi x
def W:ℝ:=T.U-T.L
def theta:ℝ:=(1-T.L)/T.W
def density (x:ℝ):ℝ:=(1-T.theta)*T.lo x+T.theta*T.hi x

theorem masses:T.L≤1 ∧ 1≤T.U :=by
  have low:=intervalIntegral.integral_mono_on zero_le_one T.lower_int (physical_integrable ..)
    (fun x hx=>(T.enclosed x hx).2.1)
  have high:=intervalIntegral.integral_mono_on zero_le_one (physical_integrable ..) T.upper_int
    (fun x hx=>(T.enclosed x hx).2.2)
  rw [MellinMixedKKDetectorNormalization.normalized_mass] at low high
  exact ⟨low,high⟩

theorem nonnegative_width:0≤T.W := sub_nonneg.mpr (T.masses.1.trans T.masses.2)

theorem mixing:0≤T.theta ∧ T.theta≤1 :=by
  refine ⟨div_nonneg (sub_nonneg.mpr T.masses.1) T.nonnegative_width,?_⟩
  unfold theta
  rcases T.nonnegative_width.eq_or_lt with z|p
  · rw [←z,div_zero];norm_num
  · apply (div_le_one p).2;unfold W;linarith [T.masses.2]

theorem calibration:T.theta*T.W=1-T.L :=by
  rcases T.nonnegative_width.eq_or_lt with z|p
  · have e:T.U-T.L=0:=z.symm
    rw [←z,mul_zero];linarith [T.masses.1,T.masses.2]
  · exact div_mul_cancel₀ _ p.ne'

theorem complement:(1-T.theta)*T.W=T.U-1 :=by
  rw [sub_mul,one_mul,T.calibration];unfold W;ring

theorem density_nonnegative {x:ℝ} (hx:x∈Icc (0:ℝ) 1):0≤T.density x :=by
  obtain ⟨lo,L,U⟩:=T.enclosed x hx
  unfold density;positivity [T.mixing.1,sub_nonneg.mpr T.mixing.2,lo.trans (L.trans U)]

theorem normalized:(∫x in (0:ℝ)..1,T.density x)=1 :=by
  unfold density
  rw [intervalIntegral.integral_add (T.lower_int.const_mul _) (T.upper_int.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change (1-T.theta)*T.L+T.theta*T.U=1
  have E:=T.calibration;unfold W at E;nlinarith only [E]

theorem predicted (F:Response):observe F T.density 0 1=(1-T.theta)*observe F T.lo 0 1+T.theta*observe F T.hi 0 1 :=by
  unfold density observe
  have loOK:=F.integrable le_rfl zero_le_one le_rfl T.lower_int
  have hiOK:=F.integrable le_rfl zero_le_one le_rfl T.upper_int
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (loOK.const_mul _) (hiOK.const_mul _)]
  apply intervalIntegral.integral_congr;intro x _;ring

theorem variance_error (F:Response):|observe F T.density 0 1-observe F physical 0 1|≤T.theta*(1-T.theta)*T.W :=by
  have lo:=response_band F le_rfl zero_le_one le_rfl (physical_integrable ..) T.lower_int
    (fun x hx=>sub_nonneg.mpr (T.enclosed x hx).2.1)
  have hi:=response_band F le_rfl zero_le_one le_rfl T.upper_int (physical_integrable ..)
    (fun x hx=>sub_nonneg.mpr (T.enclosed x hx).2.2)
  rw [MellinMixedKKDetectorNormalization.normalized_mass] at lo hi
  change 0≤_ ∧ _≤1-T.L at lo
  change 0≤_ ∧ _≤T.U-1 at hi
  rw [←T.calibration] at lo;rw [←T.complement] at hi
  have a:=mul_le_mul_of_nonneg_left lo.2 (sub_nonneg.mpr T.mixing.2)
  have b:=mul_le_mul_of_nonneg_left hi.2 T.mixing.1
  have c:=mul_nonneg (sub_nonneg.mpr T.mixing.2) lo.1
  have d:=mul_nonneg T.mixing.1 hi.1
  rw [T.predicted]
  apply abs_le.mpr;constructor <;> nlinarith only [a,b,c,d]

theorem error (F:Response):|observe F T.density 0 1-observe F physical 0 1|≤T.W/4 :=by
  have bound:T.theta*(1-T.theta)≤1/4:=by nlinarith [sq_nonneg (T.theta-1/2)]
  refine (T.variance_error F).trans ?_
  linarith only [mul_le_mul_of_nonneg_right bound T.nonnegative_width]
end Tube

def six:Tube:=⟨MellinMixedKKSixMomentChargeWidth.lo,MellinMixedKKSixMomentChargeWidth.hi,
  MellinMixedKKSixMomentChargeWidth.lo_int,MellinMixedKKSixMomentChargeWidth.hi_int,
  fun _ h=>MellinMixedKKSixMomentChargeWidth.contains h⟩

theorem six_width:six.W≤16/(3128125*π):=MellinMixedKKSixMomentChargeWidth.integrated

theorem detector (F:Response):|observe F six.density 0 1-observe F physical 0 1|≤4/(3128125*π) :=by
  have W:=six_width
  calc _ ≤ _ := six.error F
       _ ≤ (16/(3128125*π))/4 :=by linarith only [W]
       _ = _ :=by ring

theorem every_selection {s:Set ℝ} (hs:MeasurableSet s):
    |observe (MellinMixedKKPhysicalDetectors.selection s hs) six.density 0 1-
      observe (MellinMixedKKPhysicalDetectors.selection s hs) physical 0 1|<1/2450000 :=by
  apply (detector _).trans_lt
  apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2
  linarith [Real.pi_gt_d2]

#print axioms detector
#print axioms every_selection
end
end AdS4CFT3.MellinMixedKKCalibratedEnvelope
