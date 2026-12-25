import AdS4CFT3.MellinMixedKKPhysicalDetectors
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
/-!
# Integrated restoring weights for finite-shell physical charge detectors

These moments keep the full √(1−x²) factor that was previously bounded
by one. They determine the actual mass of the quadratic optical Taylor
predictor and its shell calibration, and so distinguish a normalized
11D optical cut from an unnormalized three-row estimate.
-/
namespace AdS4CFT3.MellinMixedKKIntegratedPhaseWeight
open Real MeasureTheory Set
open scoped Interval
open MellinMixedKKAllEdgeOrders (y q)
open MellinMixedKKPhysicalChargeDensity
noncomputable section

def cosMoment (n:ℕ):ℝ:=∫t in (0:ℝ)..(π/2),cos t^n
def prefactor (n:ℕ) (x:ℝ):ℝ:=x^n*y x
def phase (n:ℕ):ℝ:=∫x in (0:ℝ)..1,prefactor n x

theorem prefactor_cont (n:ℕ):Continuous (prefactor n):=(continuous_id.pow n).mul y_cont
theorem onAngle {t:ℝ} (ht:t∈Set.Icc 0 (π/2)) : y (cos t)=sin t := by
  unfold y q
  rw [show 1-cos t^2=sin t^2 by linarith [sin_sq_add_cos_sq t],sqrt_sq]
  exact sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])

/-- Cosine substitution with its Jacobian, including the reversed limits. -/
theorem substitution (g:ℝ→ℝ) (cg:Continuous g) :
    (∫x in (0:ℝ)..1,g x)=∫t in (0:ℝ)..(π/2),g (cos t)*sin t := by
  have L:=intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π/2) (f:=cos)
    (f':=fun t=>-sin t) (g:=g) (fun t _=>hasDerivAt_cos t) continuous_sin.neg.continuousOn cg
  rw [cos_pi_div_two,cos_zero,intervalIntegral.integral_symm 0 1] at L
  have a:(∫t in (0:ℝ)..(π/2),(g ∘ cos) t*(-sin t))= -(∫t in (0:ℝ)..(π/2),g (cos t)*sin t) := by
    rw [←intervalIntegral.integral_neg];apply intervalIntegral.integral_congr
    intro t _;simp only [Function.comp_def,mul_neg]
  rw [a] at L;exact (neg_inj.mp L).symm

theorem phase_angle (n:ℕ):phase n=cosMoment n-cosMoment (n+2) := by
  unfold phase
  rw [substitution _ (prefactor_cont n)]
  unfold cosMoment
  have cn (k:ℕ):IntervalIntegrable (fun t=>cos t^k) volume 0 (π/2):=(continuous_cos.pow k).intervalIntegrable ..
  rw [←intervalIntegral.integral_sub (cn n) (cn (n+2))]
  apply intervalIntegral.integral_congr
  intro t ht;rw [Set.uIcc_of_le (by positivity:0≤π/2)] at ht
  change cos t^n*y (cos t)*sin t=cos t^n-cos t^(n+2)
  rw [onAngle ht,pow_add]
  linear_combination cos t^n*(sin_sq_add_cos_sq t)

theorem cos_step (n:ℕ):cosMoment (n+2)=((n:ℝ)+1)/((n:ℝ)+2)*cosMoment n := by
  unfold cosMoment;rw [integral_cos_pow n]
  simp [cos_pi_div_two,cos_zero,sin_zero,sin_pi_div_two]

theorem cos_values : cosMoment 6=5*π/32 ∧ cosMoment 7=16/35 ∧ cosMoment 8=35*π/256 := by
  have a:cosMoment 0=π/2:=by simp [cosMoment]
  have b:cosMoment 1=1:=by simp [cosMoment]
  have c0:=cos_step 0
  have c1:=cos_step 1
  have c2:=cos_step 2
  have c3:=cos_step 3
  have c4:=cos_step 4
  have c5:=cos_step 5
  have c6:=cos_step 6
  norm_num at c0 c1 c2 c3 c4 c5 c6
  rw [a] at c0;rw [b] at c1
  constructor
  · rw [c4,c2,c0];ring
  constructor
  · rw [c5,c3,c1];ring
  · rw [c6,c4,c2,c0];ring

theorem first_phase :
    phase 6=5*π/256 ∧ phase 7=16/315 ∧ phase 8=7*π/512 := by
  obtain ⟨a,b,c⟩:=cos_values
  constructor
  · rw [phase_angle,cos_step 6,a];push_cast;ring
  constructor
  · rw [phase_angle,cos_step 7,b];push_cast;ring
  · rw [phase_angle,cos_step 8,c];push_cast;ring

/-- The integral of a *general* three-term polynomial with the correct
phase-space restoring factor, before choosing the CFT or true optical inputs. -/
theorem integrated_quadratic (c:ℕ→ℝ) :
    (∫x in (0:ℝ)..1,predicted c 3 x)=
      K*((c 0+c 1+c 2)*phase 6+(-c 1-2*c 2)*phase 7+c 2*phase 8) := by
  have pt (x:ℝ) : predicted c 3 x =
      K*((c 0+c 1+c 2)*prefactor 6 x+(-c 1-2*c 2)*prefactor 7 x+c 2*prefactor 8 x) := by
    unfold predicted seriesPart MellinMixedKKInwardJets.h prefactor
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,one_mul]
    ring
  have it (n:ℕ) (r:ℝ):IntervalIntegrable (fun x=>r*prefactor n x) volume 0 1:=
    ((prefactor_cont n).intervalIntegrable ..).const_mul _
  simp only [pt,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add ((it 6 _).add (it 7 _)) (it 8 _),
    intervalIntegral.integral_add (it 6 _) (it 7 _)]
  simp only [intervalIntegral.integral_const_mul,phase]

/-- Exact stationary deficiency of the continuum quadratic Taylor
estimator (expressed relative to a unit mass). -/
def opticalResidual:ℝ:=(65536-20745*π)/(18000*π)

theorem jet_residual : 1-(∫x in (0:ℝ)..1,predicted MellinMixedKKInwardJets.jet 3 x)=opticalResidual := by
  rw [integrated_quadratic]
  obtain ⟨a,b,c⟩:=first_phase
  obtain ⟨u,v,w,_⟩:=MellinMixedKKInwardJets.first_six
  rw [a,b,c,u,v,w]
  unfold K opticalResidual;field_simp [pi_ne_zero];ring

end
end AdS4CFT3.MellinMixedKKIntegratedPhaseWeight
