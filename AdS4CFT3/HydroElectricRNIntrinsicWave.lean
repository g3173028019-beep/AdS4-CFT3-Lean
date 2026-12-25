import AdS4CFT3.HydroElectricRNRadialWKB
import AdS4CFT3.HydroElectricRNHorizonEnergyEstimate

/-!
# Intrinsic charged radial wave: a uniform fourth-order error with a horizon taper

This estimate takes the first-order Einstein–Maxwell radial equations
as differential equations for two functions, before choosing a global
integral representation. Its pointwise error tapers to zero at the
horizon for *all* causal frequency angles. Uniqueness or existence of
a radial solution is not inserted as a hidden hypothesis.
-/
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Intrinsic

def lapse (a x : ℝ) := 1-(1+a)*x^3+a*x^4

theorem lapse_factor (a x : ℝ) : lapse a x=(1-x)*(1+x+x^2-a*x^3) := by unfold lapse; ring

theorem lapse_positive {a x : ℝ} (ha : a<3) (h : x∈Ioo (0:ℝ) 1) : 0<lapse a x := by
  rw [lapse_factor]; apply mul_pos (sub_pos.mpr h.2)
  have d:0<(1-x)*(3*x^2+2*x+1) := mul_pos (sub_pos.mpr h.2) (by positivity [h.1])
  have p:0<(3-a)*x^3 := mul_pos (sub_pos.mpr ha) (pow_pos h.1 3)
  nlinarith only [d,p]

theorem polynomial_lapse (a x : ℝ) : Radial.val (Radial.black a) x=(lapse a x:ℂ) := by
  simp [Radial.val,Radial.black,lapse]

/-- `J` is the weighted radial derivative, not the polar Robin response.
The exterior normalization at the regular ingoing horizon is explicit. -/
structure IsWave (a k m : ℝ) (s : ℂ) (Y J : ℝ → ℂ) : Prop where
  fieldC : ContinuousOn Y (Icc (0:ℝ) 1)
  currentC : ContinuousOn J (Icc (0:ℝ) 1)
  fieldHorizon : Y 1=1
  currentHorizon : J 1=0
  fieldD : ∀x∈Ioo (0:ℝ) 1,HasDerivAt Y (J x/(lapse a x:ℂ)) x
  currentD : ∀x∈Ioo (0:ℝ) 1,HasDerivAt J
    (2*s/(lapse a x:ℂ)*J x+Radial.val (Radial.drive a k m) x*Y x) x

def trialQuotient (a k m : ℝ) (t : ℂ) := Radial.quotient (Radial.black a) (Radial.drive a k m) t

def error (a k m : ℝ) (s : ℂ) (Y J : ℝ → ℂ) (x : ℝ) :=
  J x-Radial.val (Radial.black a) x*trialQuotient a k m s⁻¹ x*Y x

def defectForce (a k m : ℝ) (t : ℂ) (Y : ℝ → ℂ) (x : ℝ) :=
  (t^4*Radial.tail (Radial.black a) (Radial.drive a k m) t x)*Y x

theorem error_equation {a k m : ℝ} {s : ℂ} {Y J : ℝ → ℂ} (W : IsWave a k m s Y J)
    (ha : a<3) (sn : s≠0) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (error a k m s Y J) (2*s/(lapse a x:ℂ)*error a k m s Y J x+
      (defectForce a k m s⁻¹ Y x-trialQuotient a k m s⁻¹ x*error a k m s Y J x)) x := by
  apply ((W.currentD x hx).fun_sub ((Radial.trial_derivative _ _ s⁻¹ x).fun_mul (W.fieldD x hx))).congr_deriv
  unfold error trialQuotient defectForce
  rw [←Radial.defect (Radial.black a) (Radial.drive a k m) x (mul_inv_cancel₀ sn),polynomial_lapse]
  field_simp [Complex.ofReal_ne_zero.mpr (lapse_positive ha hx).ne']; ring

/-- For every solution with normalized, bounded field, in the entire
causal half plane. The bound explicitly strengthens as u→1⁻, including
along the oscillatory axis. -/
theorem tapered_error {a : ℝ} (ha : a<3) (k m : ℝ) : ∃M≥0,∃B≥0,∀(s:ℂ) (Y J:ℝ→ℂ),
    0≤s.re → B<‖s‖ → IsWave a k m s Y J → (∀x∈Icc (0:ℝ) 1,‖Y x‖≤2) →
    ∀u∈Icc (0:ℝ) 1, ‖error a k m s Y J u‖^2≤2*(M*‖s⁻¹‖^4)^2*(Real.exp (2*(1-u))-1) := by
  obtain ⟨M,mp,U⟩:=Radial.uniform (Radial.black a) (Radial.drive a k m)
  refine ⟨M,mp,max 1 (2*M),zero_le_one.trans (le_max_left ..),?_⟩
  intro s Y J sp large W YBound u hu
  have lp:1<‖s‖ := (le_max_left ..).trans_lt large
  have np:0<‖s‖ := zero_lt_one.trans lp
  have tin:‖s⁻¹‖≤1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ lp.le
  have little:M*‖s⁻¹‖≤1/2 := by
    have p:2*M<‖s‖ := (le_max_right ..).trans_lt large
    rw [norm_inv,←div_eq_mul_inv,div_le_iff₀ np]; linarith
  have g:Continuous (trialQuotient a k m s⁻¹) := by unfold trialQuotient Radial.quotient Radial.pack; fun_prop
  apply Energy.backward_bound (sCoeff:=fun _=>s) (g:=trialQuotient a k m s⁻¹) (b:=defectForce a k m s⁻¹ Y)
    (f:=lapse a) (H:=M*‖s⁻¹‖^4) (by positivity)
    (W.currentC.sub (((Radial.valContinuous _).mul g).continuousOn.mul W.fieldC))
    (by simp [W.currentHorizon,polynomial_lapse,lapse])
    (fun x h=>lapse_positive ha h) (fun _ _=>sp)
    (fun x h=>(U _ tin _ ⟨h.1.le,h.2.le⟩).1.trans little) _ (fun x h=>error_equation W ha (norm_pos_iff.mp np) h) hu
  intro x h; unfold defectForce; rw [norm_mul,norm_mul,norm_pow]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (U _ tin _ ⟨h.1.le,h.2.le⟩).2 (by positivity))
    (YBound _ ⟨h.1.le,h.2.le⟩) (norm_nonneg _) (by positivity)).trans_eq; ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Intrinsic
