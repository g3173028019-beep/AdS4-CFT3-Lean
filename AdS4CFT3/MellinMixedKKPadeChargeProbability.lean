import AdS4CFT3.MellinMixedKKPadeOpticalCut
import AdS4CFT3.MellinMixedKKNormalizedDetectorBound
/-!
# A full-charge detector guarantee from just four limiting CFT data

Restore x⁶√(1−x²) to the cubic-data Padé predictor, and normalize its
integral to unity independently of the 11D target. Every measurable
physical-charge event or efficiency then has absolute probability error
at most 256/(2480625π)<1/30000. The extra optical input used to audit
this error is positivity and the fourth *bulk* moment, not a fifth CFT
input or any finite-shell interior observable. Saturation is not claimed.
-/
namespace AdS4CFT3.MellinMixedKKPadeChargeProbability
open Real Set MeasureTheory
open scoped Interval
open MellinMixedKKInwardJets (h)
open MellinMixedKKAllEdgeOrders (ratio y q)
open MellinMixedKKPadeMomentMatch (den num)
open MellinMixedKKPadeOpticalCut (variance den_positive den_coercive numerator_positive variance_bounds)
open MellinMixedKKPhysicalChargeDensity (physical K K_pos y_cont y_bounds physical_ratio physical_integrable)
open MellinMixedKKOpticalBetaRemainder (weight beta)
open MellinMixedKKPhysicalDetectors (Response observe response_band)
noncomputable section

def prediction (x:ℝ):ℝ:=K*x^6*y x*(num (h x)/den (h x))
def ceiling:ℝ:=K*(16/9)*(4/11025)
def tol:ℝ:=256/(2480625*π)
def Z:ℝ:=∫x in (0:ℝ)..1,prediction x
def probability (x:ℝ):ℝ:=prediction x/Z

theorem nonnegative {x:ℝ} (hx:0≤x):0≤prediction x := by
  unfold prediction
  positivity [K_pos,(y_bounds x).1,(numerator_positive hx),(den_positive hx)]

theorem integrable:IntervalIntegrable prediction volume 0 1:=by
  have N:Continuous (fun x=>num (h x)):=by unfold num h;fun_prop
  have D:Continuous (fun x=>den (h x)):=by unfold den h;fun_prop
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact (((continuous_const.mul (continuous_id.pow 6)).mul y_cont).continuousOn.mul
    (N.continuousOn.div D.continuousOn (fun x hx=>(den_positive hx.1).ne')))

theorem signed_density {x:ℝ} (hx:0<x) (xu:x<1):
    physical x-prediction x=K*x^6*y x*(h x^4*variance x/den (h x)^2) := by
  rw [physical_ratio hx xu];unfold prediction;rw [←mul_sub,MellinMixedKKPadeOpticalCut.exact hx xu]

theorem rational_bound {x:ℝ} (hx:0<x) (xu:x<1):
    0≤h x^4*variance x/den (h x)^2 ∧
    h x^4*variance x/den (h x)^2≤h x^4*((4/11025)/x)/(((3/4)*x)^2) := by
  obtain ⟨v0,v1⟩:=variance_bounds hx xu
  have hp:0≤h x^4:=by positivity
  have d0:0<(3/4)*x:=by positivity
  have p:(0:ℝ)<den (h x):=den_positive hx.le
  have sq:((3/4)*x)^2≤den (h x)^2:=(sq_le_sq₀ d0.le p.le).2 (den_coercive x)
  constructor
  · exact div_nonneg (mul_nonneg hp v0) (sq_nonneg _)
  · exact (div_le_div_of_nonneg_left (mul_nonneg hp v0) (sq_pos_of_pos d0) sq).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left v1 hp) (sq_nonneg _))

theorem envelope {x:ℝ} (hx:x∈Set.Icc (0:ℝ) 1) :
    0≤physical x-prediction x ∧ physical x-prediction x≤ceiling*weight 3 4 x := by
  rcases hx with ⟨xl,xr⟩
  rcases xl.eq_or_lt with rfl|xp
  · simp [prediction,physical,weight]
  rcases xr.eq_or_lt with rfl|xu
  · have Y:y 1=0:=by norm_num [y,q]
    simp [physical,prediction,weight,Y]
  rw [signed_density xp xu]
  have pp:0≤K*x^6:=by positivity [K_pos]
  have D:=rational_bound xp xu
  refine ⟨mul_nonneg (mul_nonneg pp (y_bounds x).1) D.1,?_⟩
  calc
    _ ≤ (K*x^6)*(h x^4*((4/11025)/x)/(((3/4)*x)^2)) :=
      mul_le_mul (mul_le_of_le_one_right pp (y_bounds x).2) D.2 D.1 pp
    _ = _ := by unfold ceiling weight h;field_simp [xp.ne'];ring

theorem bandwidth:beta 3 4=1/280 := by
  rw [MellinMixedKKOpticalBetaRemainder.recurrence 2,MellinMixedKKOpticalBetaRemainder.recurrence 1,
    MellinMixedKKOpticalBetaRemainder.recurrence 0,MellinMixedKKOpticalBetaRemainder.zero_row]
  norm_num

theorem total_band : 0≤1-Z ∧ 1-Z≤tol := by
  have id:(∫x in (0:ℝ)..1,physical x-prediction x)=1-Z:=by
    rw [intervalIntegral.integral_sub (physical_integrable ..) integrable,
      MellinMixedKKDetectorNormalization.normalized_mass];rfl
  have M:=(physical_integrable 0 1).sub integrable
  have T:=intervalIntegral.integral_mono_on (μ:=volume)
    (f:=fun x=>physical x-prediction x) (g:=fun x=>ceiling*weight 3 4 x) zero_le_one M
    ((MellinMixedKKOpticalBetaRemainder.integrable ..).const_mul ceiling) (fun x hx=>(envelope hx).2)
  rw [id,intervalIntegral.integral_const_mul] at T
  have A:ceiling*(∫x in (0:ℝ)..1,weight 3 4 x)=tol:=by
    change ceiling*beta 3 4=tol
    rw [bandwidth];unfold ceiling K tol;ring
  exact ⟨by rw [←id];apply intervalIntegral.integral_nonneg zero_le_one;exact fun x hx=>(envelope hx).1,T.trans_eq A⟩

theorem tol_small : tol<1/30000 := by
  unfold tol;apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2;linarith [pi_gt_d2]

theorem positive_mass:0<Z:=by linarith [total_band.2,tol_small]
theorem probability_integrable:IntervalIntegrable probability volume 0 1:=integrable.mul_const Z⁻¹
theorem unit : (∫x in (0:ℝ)..1,probability x)=1 := by
  unfold probability;rw [intervalIntegral.integral_div];exact div_self positive_mass.ne'

theorem normalized_lower {x:ℝ} (hx:x∈Set.Icc (0:ℝ) 1) : prediction x≤probability x :=
  (le_div_iff₀ positive_mass).2 (mul_le_of_le_one_right (nonnegative hx.1) (by linarith [total_band.1]))

/-- Absolute probability error for *any* Borel detector of the measured
charge x, including a disconnected union of arbitrarily many intervals. -/
theorem all_detectors (F:Response) : |observe F probability 0 1-observe F physical 0 1|≤tol := by
  have O:=response_band F le_rfl zero_le_one le_rfl (physical_integrable ..) integrable
    (fun x hx=>(envelope hx).1)
  have P:=response_band F le_rfl zero_le_one le_rfl probability_integrable integrable
    (fun x hx=>sub_nonneg.mpr (normalized_lower hx))
  rw [unit] at P;rw [MellinMixedKKDetectorNormalization.normalized_mass] at O
  change 0≤_ ∧ _≤1-Z at O P
  exact abs_le.mpr ⟨by linarith [O.2,P.1,total_band.2],by linarith [O.1,P.2,total_band.2]⟩

theorem all_events {s:Set ℝ} (hs:MeasurableSet s) :
    |observe (MellinMixedKKPhysicalDetectors.selection s hs) probability 0 1-
     observe (MellinMixedKKPhysicalDetectors.selection s hs) physical 0 1|<1/30000 :=
  (all_detectors _).trans_lt tol_small

#print axioms all_detectors
#print axioms all_events
end
end AdS4CFT3.MellinMixedKKPadeChargeProbability
