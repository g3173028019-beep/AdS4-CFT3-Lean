import AdS4CFT3.HydroElectricRNRadialWKB
import AdS4CFT3.HydroElectricRNDefectControl

/-!
# Whole-half-plane error for an actual charged radial wave

The error bound is uniform on the entire exterior, up to and including
the horizon. It is obtained for the two-field equation before taking the
boundary current/source ratio. The same estimate therefore controls
oscillatory real-frequency asymptotics and positive Euclidean ones.
-/
noncomputable section
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
open Real Complex Set Filter Asymptotics
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
open Hor.RN GlobalRN

theorem black_actual (a x : ℝ) : Radial.val (Radial.black a) x=(Planar.f a x:ℂ) := by
  simp [Radial.val,Radial.black,Planar.f] <;> push_cast <;> ring

theorem drive_actual (a k m : ℝ) {x : ℝ} (h : x∈Icc (0:ℝ) 1) :
    Radial.val (Radial.drive a k m) x=DC.lift (potential a k m) x := by
  rw [potential_real a k m h]; simp [Radial.val,Radial.drive] <;> push_cast <;> ring

def profile (a k m : ℝ) (t : ℂ) (x : ℝ) := Radial.quotient (Radial.black a) (Radial.drive a k m) t x

def residual (a k m : ℝ) (t : ℂ) (x : ℝ) := t^4*Radial.tail (Radial.black a) (Radial.drive a k m) t x

def discrepancy {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (k m x : ℝ) :=
  GlobalRN.current ha hs (potential a k m) x-
    Radial.val (Radial.black a) x*profile a k m s⁻¹ x*field ha hs (potential a k m) x

theorem discrepancy_derivative {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (sn : s≠0)
    (k m : ℝ) {x : ℝ} (hx : x∈Ico (0:ℝ) 1) :
    HasDerivAt (discrepancy ha hs k m) (2*s/(Planar.f a x:ℂ)*discrepancy ha hs k m x+
      (residual a k m s⁻¹ x*field ha hs (potential a k m) x-
        profile a k m s⁻¹ x*discrepancy ha hs k m x)) x := by
  have W:=actual_wave ha hs (potential a k m)
  apply ((W.dj x hx).fun_sub ((Radial.trial_derivative (Radial.black a) (Radial.drive a k m) s⁻¹ x).fun_mul
    (W.dy x hx))).congr_deriv
  change _=(2*s/(Planar.f a x:ℂ)*discrepancy ha hs k m x+(_-_))
  unfold residual discrepancy profile
  rw [← Radial.defect (Radial.black a) (Radial.drive a k m) x (mul_inv_cancel₀ sn),
    drive_actual a k m ⟨hx.1,hx.2.le⟩,black_actual]
  field_simp [Axial.fn ha hx]; ring

theorem discrepancy_continuous {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (k m : ℝ) :
    ContinuousOn (discrepancy ha hs k m) (Icc (0:ℝ) 1) := by
  have p:Continuous (profile a k m s⁻¹) := by unfold profile Radial.quotient Radial.pack; fun_prop
  exact (current_interval ha hs _).sub (((Radial.valContinuous _).mul p).continuousOn.mul
    (field_continuous ha hs _).continuousOn)

/-- A concrete O(|s|⁻⁴) estimate, without an angle cutoff. The threshold
and multiplier depend on the equilibrium and the selected master sheet,
not on the radial location, spectral ray or sign of the real frequency. -/
theorem actual_error_uniform {a : ℝ} (ha : a<3) (k m : ℝ) :
    ∃A≥0,∃B≥0,∀(s:ℂ) (hs:0≤s.re), B<‖s‖ → ∀x∈Icc (0:ℝ) 1,
      ‖discrepancy ha hs k m x‖≤A*‖s⁻¹‖^4 := by
  obtain ⟨M,mp,U⟩:=Radial.uniform (Radial.black a) (Radial.drive a k m)
  let W:=potential a k m; let B:=max 1 (max (2*M) (2*‖W‖))
  have bp:0≤B := zero_le_one.trans (le_max_left ..)
  refine ⟨4*M,by positivity,B,bp,?_⟩; intro s hs big x hx
  have one:1<‖s‖ := (le_max_left ..).trans_lt big
  have sp:0<‖s‖ := zero_lt_one.trans one
  have mm:2*M<‖s‖ := ((le_max_left ..).trans (le_max_right ..)).trans_lt big
  have ww:2*‖W‖<‖s‖ := ((le_max_right ..).trans (le_max_right ..)).trans_lt big
  have tin:‖s⁻¹‖≤1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ one.le
  have size:M*‖s⁻¹‖≤1/2 := by rw [norm_inv,← div_eq_mul_inv,div_le_iff₀ sp]; linarith
  have g:Continuous (profile a k m s⁻¹) := by unfold profile Radial.quotient Radial.pack; fun_prop
  have r:Continuous (residual a k m s⁻¹) := by unfold residual Radial.tail Radial.residualTail; fun_prop
  have rb (y:ℝ) (hy:y∈Icc (0:ℝ) 1) : ‖residual a k m s⁻¹ y‖≤‖s⁻¹‖^4*M := by
    unfold residual
    rw [norm_mul ((s⁻¹)^4) _,norm_pow s⁻¹ 4]
    exact mul_le_mul_of_nonneg_left (U s⁻¹ tin y hy).2 (pow_nonneg (norm_nonneg _) 4)
  have b:=stable_terminal_error ha hs (E:=discrepancy ha hs k m) (R:=residual a k m s⁻¹)
    (g:=profile a k m s⁻¹) (Y:=field ha hs W) (discrepancy_continuous ha hs k m)
    r.continuousOn g.continuousOn (field_continuous ha hs W).continuousOn
    (by simp [discrepancy,black_actual,(unit_at_horizon ha hs W).2,W])
    (fun y hy=>discrepancy_derivative ha hs (norm_pos_iff.mp sp) k m hy)
    (H:=‖s⁻¹‖^4*M) (by positivity)
    rb
    (fun y hy=>(U _ tin _ hy).1.trans size)
    (fun y hy=>by rw [←radial_field ha hs W hy]; exact (DC.lift_bound ..).trans (high_frequency_field ha hs W ww).1) hx
  exact b.trans_eq (by ring)

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
