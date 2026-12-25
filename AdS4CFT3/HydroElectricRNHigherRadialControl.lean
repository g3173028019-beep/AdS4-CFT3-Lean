import AdS4CFT3.HydroElectricRNRadialNewtonHierarchy
import AdS4CFT3.HydroElectricRNIntrinsicNormalization

/-!
# Finite-order RN radial current estimates at arbitrary causal angles

For every chosen finite order the polynomial radial hierarchy controls
the true radial current. The constants and high-frequency threshold
may grow with the order: this is an asymptotic, not a convergent WKB
series. The horizon taper and the nonvanishing boundary field are both
derived separately rather than assumed at orders above five.
-/
noncomputable section
set_option maxHeartbeats 410000
set_option backward.isDefEq.respectTransparency false
open Real Complex Polynomial Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Intrinsic.Orders
open Radial.Hierarchy

def coefficients (a k m : ℝ) (n : ℕ) := pair (lift (Radial.black a)) (lift (Radial.drive a k m)) n

def g (a k m : ℝ) (n : ℕ) (t : ℂ) (x : ℝ) := t*read (coefficients a k m n).1 t x

def tail (a k m : ℝ) (n : ℕ) (t : ℂ) (x : ℝ) := read (coefficients a k m n).2 t x

def slope (a k m : ℝ) (n : ℕ) (t : ℂ) (x : ℝ) :=
  t*read ((lift (Radial.black a))*(coefficients a k m n).1).derivative t x

def error (a k m : ℝ) (n : ℕ) (s : ℂ) (Y J : ℝ→ℂ) (x : ℝ) :=
  J x-Radial.val (Radial.black a) x*g a k m n s⁻¹ x*Y x

theorem slope_ef (a k m : ℝ) (n : ℕ) (x : ℝ) {s t : ℂ} (st : s*t=1) :
    2*s*g a k m n t x-Radial.val (Radial.black a) x*(g a k m n t x)^2+Radial.val (Radial.drive a k m) x-
    slope a k m n t x=t^n*tail a k m n t x := by
  have h:=evaluated (Radial.black a) (Radial.drive a k m) n t x
  unfold g slope tail; rw [show 2*s*(t*read (coefficients a k m n).1 t x)=2*(s*t)*read (coefficients a k m n).1 t x by ring,st,mul_one]; exact h

theorem trialD (a k m : ℝ) (n : ℕ) (t : ℂ) (x : ℝ) :
    HasDerivAt (fun y=>Radial.val (Radial.black a) y*g a k m n t y) (slope a k m n t x) x := by
  have h:=(read_derivative ((lift (Radial.black a))*(coefficients a k m n).1) t x).const_mul t
  convert h using 1
  funext y; unfold g; have p:read ((lift (Radial.black a))*(coefficients a k m n).1) t y=
    read (lift (Radial.black a)) t y*read (coefficients a k m n).1 t y := by simp [Radial.Hierarchy.read,Radial.Hierarchy.slice,Radial.val]
  rw [p,read_lift]; ring
  rfl

theorem error_deriv {a k m : ℝ} {s : ℂ} {Y J : ℝ→ℂ} (W : IsWave a k m s Y J)
    (ha : a<3) (sn : s≠0) (n : ℕ) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (error a k m n s Y J) (2*s/(lapse a x:ℂ)*error a k m n s Y J x+
      ((s⁻¹)^n*tail a k m n s⁻¹ x*Y x-g a k m n s⁻¹ x*error a k m n s Y J x)) x := by
  apply ((W.currentD x hx).fun_sub ((trialD a k m n s⁻¹ x).fun_mul (W.fieldD x hx))).congr_deriv
  unfold error; rw [←slope_ef a k m n x (mul_inv_cancel₀ sn),polynomial_lapse]
  field_simp [Complex.ofReal_ne_zero.mpr (lapse_positive ha hx).ne']; ring

theorem bounded_residual {t R y : ℂ} (n : ℕ) {M : ℝ} (mp : 0≤M) (rb : ‖R‖≤M) (yb : ‖y‖≤2) :
    ‖t^n*R*y‖≤2*(M*‖t‖^n) := by
  rw [norm_mul (t^n*R) y,norm_mul (t^n) R,norm_pow t n]
  calc ‖t‖^n*‖R‖*‖y‖≤(‖t‖^n*M)*2 := mul_le_mul (mul_le_mul_of_nonneg_left rb (pow_nonneg (norm_nonneg t) n)) yb (norm_nonneg _) (mul_nonneg (pow_nonneg (norm_nonneg t) n) mp)
       _=_ := by ac_rfl

/-- For every finite n, including the real-frequency boundary and the
normalized future horizon, with no global analyticity requirement. -/
theorem all_finite_orders {a : ℝ} (ha : a<3) (k m : ℝ) (n : ℕ) :
    ∃M≥0,∃B≥0,∀(s:ℂ) (Y J:ℝ→ℂ),0≤s.re → B<‖s‖ → IsWave a k m s Y J → ∀x∈Icc (0:ℝ) 1,
    ‖error a k m n s Y J x‖^2≤2*(M*‖s⁻¹‖^n)^2*(Real.exp (2*(1-x))-1) := by
  obtain ⟨M,mp,U⟩:=Radial.Hierarchy.uniform (Radial.black a) (Radial.drive a k m) n
  obtain ⟨A,_,N⟩:=normalization ha k m; let B:=max A (max 1 (2*M))
  refine ⟨M,mp,B,zero_le_one.trans ((le_max_left ..).trans (le_max_right ..)),?_⟩
  intro s Y J hs lg wave x hx
  have m1:1<‖s‖ := ((le_max_left ..).trans (le_max_right ..)).trans_lt lg
  have sp:0<‖s‖ := zero_lt_one.trans m1; have sn:=norm_pos_iff.mp sp
  have ti:‖s⁻¹‖≤1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ m1.le
  have sm:M*‖s⁻¹‖≤1/2 := by have mm:2*M<‖s‖ := ((le_max_right ..).trans (le_max_right ..)).trans_lt lg; rw [norm_inv,←div_eq_mul_inv,div_le_iff₀ sp]; linarith only [mm]
  have cg:Continuous (g a k m n s⁻¹) := by
    change Continuous (fun x:ℝ=>s⁻¹*Radial.Hierarchy.read (coefficients a k m n).1 s⁻¹ x)
    have rr:Continuous (Radial.val (Radial.Hierarchy.slice (coefficients a k m n).1 s⁻¹)) := Radial.valContinuous _
    exact (continuous_const (y:=s⁻¹)).mul rr
  apply Energy.backward_bound (sCoeff:=fun _=>s) (g:=g a k m n s⁻¹) (f:=lapse a)
    (b:=fun v=>(s⁻¹)^n*tail a k m n s⁻¹ v*Y v) (H:=M*‖s⁻¹‖^n) (by positivity)
    (wave.currentC.sub (((Radial.valContinuous _).mul cg).continuousOn.mul wave.fieldC))
    (by simp [error,wave.currentHorizon,polynomial_lapse,lapse]) (fun v hv=>lapse_positive ha hv)
    (fun _ _=>hs) (fun v hv=>(U _ ti v ⟨hv.1.le,hv.2.le⟩).1.trans sm) _
    (fun v hv=>error_deriv wave ha sn n hv) hx
  intro v hv; have h:v∈Icc (0:ℝ) 1 := ⟨hv.1.le,hv.2.le⟩
  exact bounded_residual n mp (U _ ti v h).2 (N s Y J hs ((le_max_left ..).trans_lt lg) wave v h).1

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Intrinsic.Orders
