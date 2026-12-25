import AdS4CFT3.MellinMixedKKFiveDataDetector
/-!
# A normalized five-edge-input surrogate for the full mixed KK probability

Independent optical unitarity fixes the target's total mass to one.
Choose the unique convex interpolation of the rational envelopes with
that same mass (either endpoint suffices when the enclosure degenerates).
Unlike the midpoint rule, this is a nonnegative unit probability density.
Simultaneously for every measured charge efficiency and Borel selection,
its deviation is at most one quarter of the certified integrated gap.
-/
namespace AdS4CFT3.MellinMixedKKFiveDataProbability
open Real Set MeasureTheory
open scoped Interval
open MellinMixedKKFiveDataDetector (lo hi tol lo_int hi_int contains every_detector integral_cap tolerance)
open MellinMixedKKPhysicalChargeDensity (physical physical_integrable K_pos y_bounds)
open MellinMixedKKPhysicalDetectors (Response observe response_band)
noncomputable section

def L:ℝ:=∫x in (0:ℝ)..1,lo x
def U:ℝ:=∫x in (0:ℝ)..1,hi x
def W:ℝ:=U-L
def θ:ℝ:=(1-L)/W
def density (x:ℝ):ℝ:=(1-θ)*lo x+θ*hi x

theorem mass_band:L≤1 ∧ 1≤U := by
  have l:=intervalIntegral.integral_mono_on zero_le_one lo_int (physical_integrable ..) (fun _ hx=>(contains hx).1)
  have u:=intervalIntegral.integral_mono_on zero_le_one (physical_integrable ..) hi_int (fun _ hx=>(contains hx).2)
  rw [MellinMixedKKDetectorNormalization.normalized_mass] at l u
  exact ⟨l,u⟩

theorem W_nonneg:0≤W:=sub_nonneg.mpr (mass_band.1.trans mass_band.2)
theorem W_le:W≤tol:=integral_cap
theorem θ_bounds:0≤θ ∧ θ≤1 := by
  unfold θ;refine ⟨div_nonneg (sub_nonneg.mpr mass_band.1) W_nonneg,?_⟩
  rcases W_nonneg.eq_or_lt with w|w
  · rw [←w,div_zero];norm_num
  · apply (div_le_one w).2;unfold W;linarith [mass_band.2]

theorem calibration:θ*W=1-L := by
  rcases W_nonneg.eq_or_lt with w|w
  · have z:U-L=0:=w.symm
    rw [←w,mul_zero];linarith [mass_band.1,mass_band.2]
  · exact div_mul_cancel₀ _ w.ne'

theorem complement:(1-θ)*W=U-1 := by
  rw [sub_mul,one_mul,calibration];unfold W;ring

theorem positive_density {x:ℝ} (hx:x∈Set.Icc (0:ℝ) 1):0≤density x:=by
  have r0:0≤lo x:=by
    unfold lo
    positivity [K_pos,hx.1,(y_bounds x).1,
      MellinMixedKKRadauChargeBracket.lower_num_pos hx.1,MellinMixedKKRadauChargeBracket.lower_den_pos hx.1]
  have r1:=r0.trans ((contains hx).1.trans (contains hx).2)
  unfold density;positivity [sub_nonneg.mpr θ_bounds.2,θ_bounds.1]

theorem density_integrable:IntervalIntegrable density volume 0 1:=
  (lo_int.const_mul (1-θ)).add (hi_int.const_mul θ)

theorem normalized:(∫x in (0:ℝ)..1,density x)=1 := by
  unfold density
  rw [intervalIntegral.integral_add (lo_int.const_mul _) (hi_int.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change (1-θ)*L+θ*U=1
  have e:=calibration
  unfold W at e
  linarith only [show (1-θ)*L+θ*U=L+θ*(U-L) by ring,e]

theorem signal (F:Response):observe F density 0 1=(1-θ)*observe F lo 0 1+θ*observe F hi 0 1 := by
  unfold observe density
  have loOk:=F.integrable le_rfl zero_le_one le_rfl lo_int
  have hiOk:=F.integrable le_rfl zero_le_one le_rfl hi_int
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (loOk.const_mul _) (hiOk.const_mul _)]
  apply intervalIntegral.integral_congr;intro x _;ring

/-- Sharper bound with the actual envelope interpolation coefficient.
No assumptions of smooth detector response or connected acceptance. -/
theorem adaptive_error (F:Response):
    |observe F density 0 1-observe F physical 0 1|≤θ*(1-θ)*W := by
  have low:=response_band F le_rfl zero_le_one le_rfl (physical_integrable ..) lo_int
    (fun x hx=>sub_nonneg.mpr (contains hx).1)
  have high:=response_band F le_rfl zero_le_one le_rfl hi_int (physical_integrable ..)
    (fun x hx=>sub_nonneg.mpr (contains hx).2)
  rw [MellinMixedKKDetectorNormalization.normalized_mass] at low high
  change 0≤_ ∧ _≤1-L at low
  change 0≤_ ∧ _≤U-1 at high
  rw [←calibration] at low;rw [←complement] at high
  have p:=mul_le_mul_of_nonneg_left low.2 (sub_nonneg.mpr θ_bounds.2)
  have q:=mul_le_mul_of_nonneg_left high.2 θ_bounds.1
  have pn:=mul_nonneg (sub_nonneg.mpr θ_bounds.2) low.1
  have qn:=mul_nonneg θ_bounds.1 high.1
  rw [signal]
  apply abs_le.mpr
  constructor <;> nlinarith only [p,q,pn,qn]

theorem every_detector_error (F:Response):
    |observe F density 0 1-observe F physical 0 1|≤tol/4 := by
  have frac:θ*(1-θ)≤1/4:=by nlinarith [sq_nonneg (θ-1/2)]
  calc
    _ ≤ _ := adaptive_error F
    _ ≤ (1/4)*W :=mul_le_mul_of_nonneg_right frac W_nonneg
    _ ≤ tol/4 := by linarith only [W_le]

theorem every_event {s:Set ℝ} (hs:MeasurableSet s):
    |observe (MellinMixedKKPhysicalDetectors.selection s hs) density 0 1-
     observe (MellinMixedKKPhysicalDetectors.selection s hs) physical 0 1|<1/480000 := by
  apply (every_detector_error _).trans_lt;linarith only [tolerance]

#print axioms normalized
#print axioms every_event
end
end AdS4CFT3.MellinMixedKKFiveDataProbability
