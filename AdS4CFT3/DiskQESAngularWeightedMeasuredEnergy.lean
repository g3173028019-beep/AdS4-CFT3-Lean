import AdS4CFT3.DiskQESAngularWeightedEnergyEndpoints
import AdS4CFT3.DiskQESAngularGloballyMeasurableWeightedResponse
import AdS4CFT3.DiskQESAngularFiniteCorrectionCore

/-!
# Actual measured energy of noncompact weighted harmonic corrections

The weighted finite-energy theorem controls the actual 2D Jacobi
density uniformly in angle and on the full physical chart.
Source measurability guarantees a globally measured height whose
derivative is the true Green derivative. The two corrected
harmonics therefore satisfy all measured quadratic contracts of
the fixed-physical-cutoff theorem.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic Renyi.Disk

local instance weightedDiskMeasureFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem weighted_radial_measurable (n : ℝ) {j : ℝ→ℝ} :
    Measurable (leadingRadial n j) := by
  have M:=measurable_deriv (response n j)
  unfold leadingRadial harmonicJetR wave;fun_prop

theorem weighted_angular_measurable (n : ℝ) {j : ℝ→ℝ} (J : Measurable j):
    Measurable (leadingAngular n j) := by
  have G:=measurable_weighted_response n J
  unfold leadingAngular harmonicJetA waveFlux wave;fun_prop

theorem weighted_harmonic_quad_control (n : ℝ) {j : ℝ→ℝ} (S : EndpointWeightedSource n j)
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
    rw [(weights_agree x.1).1,(weights_agree x.1).2,(weighted_response_deriv (endpoint_source_is_split S) T).deriv]
    simp
    nlinarith only [E,F]

theorem weighted_quad_integrable {n : ℝ} (N : 1<n) {j : ℝ→ℝ}
    (S : EndpointWeightedSource n j) (J : Measurable j):
    Integrable (fullQuad (leadingRadial n j) (leadingAngular n j)) diskMeasure := by
  obtain ⟨C,A⟩:=isCompact_Icc.exists_bound_of_continuousOn (weighted_response_energy_closed N S)
  have G:=weighted_radial_measurable n (j:=j)
  have H:=weighted_angular_measurable n J
  have P0 : Measurable (fun x:ℝ×ℝ=>radialWeight x.1):=by unfold radialWeight AnnularRT.ang;fun_prop
  have Q0 : Measurable (fun x:ℝ×ℝ=>angularWeight x.1):=by unfold angularWeight AnnularRT.ang;fun_prop
  have M : Measurable (fullQuad (leadingRadial n j) (leadingAngular n j)):=by
    unfold fullQuad quadratic;fun_prop
  apply (integrable_const (|C|/2)).mono' M.aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  obtain ⟨L,U⟩:=weighted_harmonic_quad_control n S X
  rw [Real.norm_of_nonneg L]
  have B:|responseEnergy n j x.1|≤C:=by simpa only [Real.norm_eq_abs] using A x.1 (Ioo_subset_Icc_self X)
  exact U.trans (div_le_div_of_nonneg_right ((le_abs_self _).trans (B.trans (le_abs_self C))) (by norm_num))

theorem weighted_correction_measure_jets {n : ℝ} {k l : ℝ→ℝ}
    (K : Measurable k) (L : Measurable l):
    AEMeasurable (correctingRadial n (fun t=> -response n k t) (fun t=> -response (3*n) l t)) diskMeasure ∧
      AEMeasurable (correctingAngular n (fun t=> -response n k t) (fun t=> -response (3*n) l t)) diskMeasure := by
  rw [correcting_radial_def,correcting_angular_def]
  exact ⟨((weighted_radial_measurable n (j:=k)).neg.sub (weighted_radial_measurable (3*n) (j:=l))).aemeasurable,
    ((weighted_angular_measurable n K).neg.sub (weighted_angular_measurable (3*n) L)).aemeasurable⟩

theorem weighted_correction_quad_integrable {n : ℝ} (N : 1<n) {k l : ℝ→ℝ}
    (K : EndpointWeightedSource n k) (L : EndpointWeightedSource (3*n) l)
    (MK : Measurable k) (ML : Measurable l):
    Integrable (fullQuad (correctingRadial n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
      (correctingAngular n (fun t=> -response n k t) (fun t=> -response (3*n) l t))) diskMeasure := by
  have N3:1<3*n:=by linarith
  have A:=weighted_quad_integrable N K MK
  have B:=weighted_quad_integrable N3 L ML
  have I:=corrected_quad_integrable (weighted_radial_measurable n (j:=k)).aemeasurable
    (weighted_angular_measurable n MK).aemeasurable (weighted_radial_measurable (3*n) (j:=l)).aemeasurable
    (weighted_angular_measurable (3*n) ML).aemeasurable A B 1
  apply I.congr
  apply ae_of_all;intro x
  rw [correcting_radial_def,correcting_angular_def]
  unfold fullQuad quadratic;ring

theorem actual_weighted_corrected_height_measurable {n : ℝ} {j k l : ℝ→ℝ}
    (J : Measurable j) (K : Measurable k) (L : Measurable l) (eps : ℝ):
    Measurable (correctedResponseHeight n j k l eps) := by
  have A:=measurable_weighted_response n J
  have B:=measurable_weighted_response n K
  have C:=measurable_weighted_response (3*n) L
  have P (n c : ℝ) (f : ℝ→ℝ) (F : Measurable f) : Measurable (fun x:ℝ×ℝ=>c*f x.1*cos (n*x.2)) :=
    (measurable_const.mul (F.comp measurable_fst)).mul (measurable_cos.comp (measurable_const.mul measurable_snd))
  exact ((P n eps (response n j) A).add (P n (-eps^3) (response n k) B)).add (P (3*n) (-eps^3) (response (3*n) l) C)

#print axioms weighted_correction_quad_integrable
end AdS4CFT3.DiskQES.Angular
