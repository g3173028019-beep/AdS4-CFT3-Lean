import AdS4CFT3.DiskQESNonradialHarmonicCrossEntropy

/-!
# Actual smooth-source harmonic entropy cancellation on the full disk

The physical source j(t)cos(nφ) and correction
v(t)cos(nφ)+z(t)cos(3nφ) are integrated on the true disk measure.
The n mode is the true normalized Green response u, not an arbitrary
weak stationary shape. Fubini, angular orthogonality and the actual
radial weak equation prove cancellation of the measured correction
cross term against the affine bulk entropy force. The third harmonic
makes no such cross contribution.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Harmonic
open Angular Renyi.Disk

def projectedSourceCross (n : ℝ) (j v z : ℝ→ℝ) (x : ℝ×ℝ) :=
  j x.1*cos (n*x.2)*crossModeR n v z x

theorem actual_full_harmonic_cross {n : ℕ} (N : 0<n) (j v z : ℝ→ℝ)
    (I : Integrable (fullCross (harmonicJetR n (deriv (response n j)))
      (harmonicJetA n (response n j)) (crossModeR n (deriv v) (deriv z)) (crossModeA n v z)) diskMeasure):
    (∫x,fullCross (harmonicJetR n (deriv (response n j)))
      (harmonicJetA n (response n j)) (crossModeR n (deriv v) (deriv z)) (crossModeA n v z) x ∂diskMeasure)=
      π*(∫t in (0:ℝ)..1,responsePair n j v t) := by
  unfold diskMeasure at *
  rw [integral_prod _ I,intervalIntegral.integral_of_le zero_le_one]
  rw [show (∫t in Ioc (0:ℝ) 1,responsePair n j v t)=(∫t in Ioo (0:ℝ) 1,responsePair n j v t) from integral_Ioc_eq_integral_Ioo,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t T
  have E : (fun φ:ℝ=>fullCross (harmonicJetR n (deriv (response n j)))
      (harmonicJetA n (response n j)) (crossModeR n (deriv v) (deriv z)) (crossModeA n v z) (t,φ))=
      (fun φ=>crossDensity t (deriv (response n j) t*cos ((n:ℝ)*φ))
      (-n*response n j t*sin ((n:ℝ)*φ))
      (deriv v t*cos (n*φ)+deriv z t*cos (3*n*φ)) (-n*v t*sin (n*φ)-3*n*z t*sin (3*n*φ))):=by
    funext φ; simp only [fullCross,harmonicJetR,harmonicJetA,waveFlux,wave,crossModeR,crossModeA,
      mul_zero,zero_mul,add_zero,zero_add]
  change (∫φ in Ioc (0:ℝ) (2*π),fullCross (harmonicJetR n (deriv (response n j)))
      (harmonicJetA n (response n j)) (crossModeR n (deriv v) (deriv z)) (crossModeA n v z) (t,φ))=π*responsePair n j v t
  rw [E,←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*π),
    actual_cross_projection N,(weights_agree t).1,(weights_agree t).2]
  unfold responsePair;ring

theorem actual_full_source_cross {n : ℕ} (N : 0<n) (j v z : ℝ→ℝ)
    (I : Integrable (projectedSourceCross n j v z) diskMeasure):
    (∫x,projectedSourceCross n j v z x ∂diskMeasure)=π*(∫t in (0:ℝ)..1,j t*v t) := by
  unfold diskMeasure at *
  rw [integral_prod _ I,intervalIntegral.integral_of_le zero_le_one]
  rw [show (∫t in Ioc (0:ℝ) 1,j t*v t)=(∫t in Ioo (0:ℝ) 1,j t*v t) from integral_Ioc_eq_integral_Ioo,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t T
  change (∫φ in Ioc (0:ℝ) (2*π),j t*cos ((n:ℝ)*φ)*(v t*cos (n*φ)+z t*cos (3*n*φ)))=_
  rw [←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*π),actual_source_projection N]
  ring

theorem actual_harmonic_cross_cancellation {n : ℕ} (N : 1<n) {j v z : ℝ→ℝ}
    (J : InteriorSource j) (V : ∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ v t)
    (UV : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0)) {axis : ℝ} (IR : Tendsto v (𝓝[<] (1:ℝ)) (𝓝 axis))
    (I : Integrable (fullCross (harmonicJetR n (deriv (response n j)))
      (harmonicJetA n (response n j)) (crossModeR n (deriv v) (deriv z)) (crossModeA n v z)) diskMeasure)
    (J0 : Integrable (projectedSourceCross n j v z) diskMeasure)
    (I1 : IntervalIntegrable (responsePair n j v) volume 0 1)
    (J1 : IntervalIntegrable (fun t=>j t*v t) volume 0 1):
    (∫x,fullCross (harmonicJetR n (deriv (response n j)))
      (harmonicJetA n (response n j)) (crossModeR n (deriv v) (deriv z)) (crossModeA n v z) x ∂diskMeasure)+
      (∫x,projectedSourceCross n j v z x ∂diskMeasure)=0 := by
  rw [actual_full_harmonic_cross (by omega : 0<n) j v z I,
    actual_full_source_cross (by omega : 0<n) j v z J0,←mul_add,
    weak_response_source (n:=(n:ℝ)) (by exact_mod_cast N) J V UV IR I1 J1,mul_zero]

#print axioms actual_harmonic_cross_cancellation
end AdS4CFT3.DiskQES.Harmonic
