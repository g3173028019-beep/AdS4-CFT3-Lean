import AdS4CFT3.DiskQESAngularSmoothResponseEnergy
import AdS4CFT3.DiskQESNonradialHarmonicOnShellEntropy

/-!
# Actual finite measured quadratic and quartic energies of smooth harmonic responses

The previously derived regular endpoint limits bound the full radial
energy. Its harmonic projection controls the actual two-dimensional
Jacobi density, and the exact quartic density is t² Q²/2. Thus for
n>1 the true harmonic response has both finite measured energies
and a.e. measurable derivative jets; no standalone global
integrability assumption is needed for these densities.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic Renyi.Disk

local instance diskMeasureFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem response_measurable (n : ℝ) {j : ℝ→ℝ} (S : InteriorSource j) :
    Measurable (response n j) := by
  have A:Continuous (fromRim n j):=continuous_iff_continuousAt.mpr (fun t=>(coef_deriv n S t).1.continuousAt)
  have B0:Continuous (toAxis n j):=continuous_iff_continuousAt.mpr (fun t=>(coef_deriv n S t).2.continuousAt)
  unfold response anchorMode U B ratio
  fun_prop

theorem response_slope_measurable (n : ℝ) {j : ℝ→ℝ} (S : InteriorSource j) :
    Measurable (responseSlope n j) := by
  have A:Continuous (fromRim n j):=continuous_iff_continuousAt.mpr (fun t=>(coef_deriv n S t).1.continuousAt)
  have B0:Continuous (toAxis n j):=continuous_iff_continuousAt.mpr (fun t=>(coef_deriv n S t).2.continuousAt)
  unfold responseSlope modeSlope vel B ratio
  fun_prop

theorem harmonic_radial_ae_measurable (n : ℝ) {j : ℝ→ℝ} (S : InteriorSource j):
    AEMeasurable (leadingRadial n j) diskMeasure := by
  have G:Measurable (harmonicJetR n (responseSlope n j)):=by
    have H:=response_slope_measurable n S
    unfold harmonicJetR wave;fun_prop
  apply G.aemeasurable.congr
  filter_upwards [ae_actual_depth] with x X
  unfold leadingRadial harmonicJetR
  rw [(response_deriv n S X).deriv]

theorem harmonic_angular_measurable (n : ℝ) {j : ℝ→ℝ} (S : InteriorSource j):
    Measurable (leadingAngular n j) := by
  have G:=response_measurable n S
  unfold leadingAngular harmonicJetA waveFlux wave;fun_prop

theorem harmonic_quad_control (n : ℝ) {j : ℝ→ℝ} (S : InteriorSource j)
    {x : ℝ×ℝ} (T : x.1∈Ioo (0:ℝ) 1):
    0≤fullQuad (leadingRadial n j) (leadingAngular n j) x ∧
    fullQuad (leadingRadial n j) (leadingAngular n j) x≤responseEnergy n j x.1/2 := by
  constructor
  · exact quadratic_nonneg (Ioo_subset_Icc_self T) _ _
  · have P:0≤p x.1:=div_nonneg (gap T.1.le T.2).le (sq_nonneg _)
    have W:0≤w x.1:=one_div_nonneg.mpr (mul_nonneg (sq_nonneg _) (gap T.1.le T.2).le)
    have A:cos (n*x.2)^2≤1:=by nlinarith only [sin_sq_add_cos_sq (n*x.2),sq_nonneg (sin (n*x.2))]
    have B:sin (n*x.2)^2≤1:=by nlinarith only [sin_sq_add_cos_sq (n*x.2),sq_nonneg (cos (n*x.2))]
    have E:=mul_le_mul_of_nonneg_left A (show 0≤p x.1*(responseSlope n j x.1)^2 by positivity)
    have F:=mul_le_mul_of_nonneg_left B (show 0≤n^2*w x.1*(response n j x.1)^2 by positivity)
    unfold fullQuad quadratic leadingRadial leadingAngular harmonicJetR harmonicJetA waveFlux wave responseEnergy
    rw [(weights_agree x.1).1,(weights_agree x.1).2,(response_deriv n S T).deriv]
    simp
    nlinarith only [E,F]

theorem actual_quad_quartic_relation {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q : ℝ):
    quartic t p q=t^2*(quadratic t p q)^2/2 := by
  unfold quartic;rw [jacobi_polar T];field_simp [T.1.ne'] <;>ring

theorem response_measured_quad_quartic {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j) :
    Integrable (fullQuad (leadingRadial n j) (leadingAngular n j)) diskMeasure ∧
      Integrable (fullQuartic (leadingRadial n j) (leadingAngular n j)) diskMeasure := by
  obtain ⟨C,A⟩:=isCompact_Icc.exists_bound_of_continuousOn (response_energy_continuous_closed N S)
  let D:=|C|
  have D0:0≤D:=abs_nonneg _
  have E (x:ℝ×ℝ) (X:x.1∈Ioo (0:ℝ) 1):responseEnergy n j x.1≤D:=by
    have B : |responseEnergy n j x.1|≤C:=by simpa only [Real.norm_eq_abs] using A x.1 (Ioo_subset_Icc_self X)
    exact (le_abs_self _).trans (B.trans (le_abs_self C))
  have G:=harmonic_radial_ae_measurable n S
  have H: AEMeasurable (leadingAngular n j) diskMeasure:=(harmonic_angular_measurable n S).aemeasurable
  have P0 : AEMeasurable (fun x:ℝ×ℝ=>radialWeight x.1) diskMeasure:=
    (by unfold radialWeight AnnularRT.ang;fun_prop : Measurable (fun x:ℝ×ℝ=>radialWeight x.1)).aemeasurable
  have Q0 : AEMeasurable (fun x:ℝ×ℝ=>angularWeight x.1) diskMeasure:=
    (by unfold angularWeight AnnularRT.ang;fun_prop : Measurable (fun x:ℝ×ℝ=>angularWeight x.1)).aemeasurable
  have M : AEMeasurable (fullQuad (leadingRadial n j) (leadingAngular n j)) diskMeasure:=by
    unfold fullQuad quadratic;fun_prop
  have A0 : AEMeasurable (fun x:ℝ×ℝ=>x.1) diskMeasure:=measurable_fst.aemeasurable
  have M1 : AEMeasurable (fun x:ℝ×ℝ=>x.1^2*(fullQuad (leadingRadial n j) (leadingAngular n j) x)^2/2) diskMeasure:=by fun_prop
  have M2 : AEMeasurable (fullQuartic (leadingRadial n j) (leadingAngular n j)) diskMeasure:=by
    apply M1.congr
    filter_upwards [ae_actual_depth] with x X
    exact (actual_quad_quartic_relation X _ _).symm
  constructor
  · apply (integrable_const (D/2)).mono' M.aestronglyMeasurable
    filter_upwards [ae_actual_depth] with x X
    obtain ⟨L,U⟩:=harmonic_quad_control n S X
    rw [Real.norm_of_nonneg L]
    exact U.trans (div_le_div_of_nonneg_right (E x X) (by norm_num))
  · apply (integrable_const (D^2/8)).mono' M2.aestronglyMeasurable
    filter_upwards [ae_actual_depth] with x X
    obtain ⟨L,U⟩:=harmonic_quad_control n S X
    have V:fullQuad (leadingRadial n j) (leadingAngular n j) x≤D/2:=U.trans (div_le_div_of_nonneg_right (E x X) (by norm_num))
    have W:x.1^2≤1:=pow_le_one₀ X.1.le X.2.le
    unfold fullQuartic
    rw [Real.norm_of_nonneg (quartic_nonneg _ _)]
    rw [actual_quad_quartic_relation X]
    change x.1^2*(fullQuad (leadingRadial n j) (leadingAngular n j) x)^2/2≤D^2/8
    have B:=mul_le_mul_of_nonneg_right W (sq_nonneg (fullQuad (leadingRadial n j) (leadingAngular n j) x))
    have C:=((sq_le_sq₀ L (by positivity)).mpr V)
    nlinarith only [B,C]

#print axioms response_measured_quad_quartic
end AdS4CFT3.DiskQES.Angular
