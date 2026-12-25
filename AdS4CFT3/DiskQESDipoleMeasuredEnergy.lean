import AdS4CFT3.DiskQESDipoleWeightedPhysicalTrace
import AdS4CFT3.DiskQESAngularWeightedMeasuredEnergy

/-!
# Actual full-disk measured energy of the exceptional dipole

The true dipole radial energy has a finite, generally nonzero
axis limit. Its continuous two-endpoint representative therefore
bounds the entire interior Jacobi density and quartic density.
The original dipole response of measurable weighted sources is
globally measurable; the actual total derivative is measurable
without redefining the radial graph. This is the physical measure
contract for both leading and first harmonic correction.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Dipole
open Harmonic AnnularRT

local instance dipoleDiskMeasureFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem measurable_dipole_response {j : ℝ→ℝ} (J : Measurable j):
    Measurable (response j) ∧ Measurable (responseSlope j) := by
  have A:Measurable rimMode:=by unfold rimMode seed axisMode;fun_prop
  have B:Measurable axisMode:=by unfold axisMode;fun_prop
  have C:Measurable (fromRim j):=Angular.measurable_oriented_primitive (A.mul J) 0
  have D:Measurable (toAxis j):=Angular.measurable_oriented_tail (B.mul J) 1
  constructor
  · unfold response;fun_prop
  · unfold responseSlope rimSlope seedSlope axisSlope seed;fun_prop

theorem measurable_dipole_generated {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    Measurable (generatedOne j) ∧ Measurable (generatedThree j) := by
  obtain ⟨U,V⟩:=measurable_dipole_response J.continuous.measurable
  constructor
  · unfold generatedOne sourceOne angOne modeRadialEnergy modeAngularEnergy angularWeight ang
    fun_prop
  · unfold generatedThree sourceThree angThree modeRadialEnergy modeAngularEnergy angularWeight ang
    fun_prop

def leadingRadial (j : ℝ→ℝ) := harmonicJetR 1 (deriv (response j))
def leadingAngular (j : ℝ→ℝ) := harmonicJetA 1 (response j)

theorem measurable_dipole_jets {j : ℝ→ℝ} (J : Measurable j):
    Measurable (leadingRadial j) ∧ Measurable (leadingAngular j) := by
  have U:Measurable (response j):=(measurable_dipole_response J).1
  have V:=measurable_deriv (response j)
  constructor
  · unfold leadingRadial harmonicJetR wave;fun_prop
  · unfold leadingAngular harmonicJetA waveFlux wave;fun_prop

theorem dipole_energy_interior_bound {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    ∃D≥0,∀t∈Ioo (0:ℝ) 1,responseEnergy j t≤D := by
  have H:ContinuousOn (responseEnergy j) (Ioo 0 1):=by
    intro t T
    have A:ContinuousAt (response j) t:=(dipole_response_deriv (endpoint_dipole_split S) T).continuousAt
    have B:ContinuousAt (responseSlope j) t:=(actual_dipole_slope_diff (endpoint_dipole_split S) T).continuousAt
    have P:ContinuousAt radialWeight t:=(dipole_radial_weight_deriv T).continuousAt
    have D:ContinuousAt ang t:=by unfold ang;fun_prop
    have X:ContinuousAt (fun t:ℝ=>t^2) t:=continuousAt_id.pow 2
    have W:ContinuousAt angularWeight t:=by
      unfold angularWeight
      exact continuousAt_const.div (X.mul D) (mul_ne_zero (pow_ne_zero 2 T.1.ne') (ang_pos T).ne')
    exact ((P.mul (B.pow 2)).add (W.mul (A.pow 2))).continuousWithinAt
  have E:=Angular.finite_endpoint_continuous_extension H (dipole_energy_rim_limit S) (dipole_energy_axis_limit S)
  obtain ⟨D,Hd⟩:=isCompact_Icc.exists_bound_of_continuousOn E
  refine ⟨|D|,abs_nonneg _,?_⟩
  intro t T
  have G:=Hd t (Ioo_subset_Icc_self T)
  rw [Function.update_of_ne T.2.ne,Function.update_of_ne T.1.ne'] at G
  rw [Real.norm_eq_abs] at G
  exact (le_abs_self _).trans (G.trans (le_abs_self _))

theorem dipole_measured_quad_control {j : ℝ→ℝ} (S : EndpointDipoleSource j)
    {x : ℝ×ℝ} (T : x.1∈Ioo (0:ℝ) 1):
    0≤fullQuad (leadingRadial j) (leadingAngular j) x ∧
    fullQuad (leadingRadial j) (leadingAngular j) x≤responseEnergy j x.1/2 := by
  constructor
  · exact quadratic_nonneg (Ioo_subset_Icc_self T) _ _
  · have P:0≤radialWeight x.1:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
    have W:0≤angularWeight x.1:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le
    have A:cos x.2^2≤1:=by nlinarith only [sin_sq_add_cos_sq x.2,sq_nonneg (sin x.2)]
    have B:sin x.2^2≤1:=by nlinarith only [sin_sq_add_cos_sq x.2,sq_nonneg (cos x.2)]
    have E:=mul_le_mul_of_nonneg_left A (show 0≤radialWeight x.1*(responseSlope j x.1)^2 by positivity)
    have F:=mul_le_mul_of_nonneg_left B (show 0≤angularWeight x.1*(response j x.1)^2 by positivity)
    unfold fullQuad quadratic leadingRadial leadingAngular harmonicJetR harmonicJetA waveFlux wave responseEnergy
    rw [(dipole_response_deriv (endpoint_dipole_split S) T).deriv]
    simp;nlinarith only [E,F]

theorem dipole_measured_quad_quartic {j : ℝ→ℝ} (S : EndpointDipoleSource j) (J : Measurable j):
    Integrable (fullQuad (leadingRadial j) (leadingAngular j)) diskMeasure ∧
      Integrable (fullQuartic (leadingRadial j) (leadingAngular j)) diskMeasure := by
  obtain ⟨D,D0,E⟩:=dipole_energy_interior_bound S
  obtain ⟨G,H⟩:=measurable_dipole_jets J
  have P0 : Measurable (fun x:ℝ×ℝ=>radialWeight x.1):=by unfold radialWeight ang;fun_prop
  have Q0 : Measurable (fun x:ℝ×ℝ=>angularWeight x.1):=by unfold angularWeight ang;fun_prop
  have M : Measurable (fullQuad (leadingRadial j) (leadingAngular j)):=by unfold fullQuad quadratic;fun_prop
  have M1:Measurable (fun x:ℝ×ℝ=>x.1^2*(fullQuad (leadingRadial j) (leadingAngular j) x)^2/2):=by fun_prop
  have M2:AEMeasurable (fullQuartic (leadingRadial j) (leadingAngular j)) diskMeasure:=by
    apply M1.aemeasurable.congr
    filter_upwards [ae_actual_depth] with x X
    exact (Angular.actual_quad_quartic_relation X _ _).symm
  constructor
  · apply (integrable_const (D/2)).mono' M.aestronglyMeasurable
    filter_upwards [ae_actual_depth] with x X
    obtain ⟨L,U⟩:=dipole_measured_quad_control S X
    rw [Real.norm_of_nonneg L]
    exact U.trans (div_le_div_of_nonneg_right (E x.1 X) (by norm_num))
  · apply (integrable_const (D^2/8)).mono' M2.aestronglyMeasurable
    filter_upwards [ae_actual_depth] with x X
    obtain ⟨L,U⟩:=dipole_measured_quad_control S X
    have V:fullQuad (leadingRadial j) (leadingAngular j) x≤D/2:=U.trans (div_le_div_of_nonneg_right (E x.1 X) (by norm_num))
    have W:x.1^2≤1:=pow_le_one₀ X.1.le X.2.le
    unfold fullQuartic
    rw [Real.norm_of_nonneg (quartic_nonneg _ _)]
    rw [Angular.actual_quad_quartic_relation X]
    change x.1^2*(fullQuad (leadingRadial j) (leadingAngular j) x)^2/2≤D^2/8
    have B:=mul_le_mul_of_nonneg_right W (sq_nonneg (fullQuad (leadingRadial j) (leadingAngular j) x))
    have C:=((sq_le_sq₀ L (by positivity)).mpr V)
    nlinarith only [B,C]

#print axioms measurable_dipole_generated
#print axioms dipole_measured_quad_quartic
end AdS4CFT3.DiskQES.Dipole
