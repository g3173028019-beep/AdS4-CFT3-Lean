import AdS4CFT3.DiskQESAngularFiniteSourcePair
import AdS4CFT3.DiskQESAngularPhysicalCorrectedEntropy

/-!
# Measured energy and source integrability of the explicit n/3n correction

The finite energies of the two genuine Green solutions imply
finite Jacobi energy of their sum; the actual source products
are bounded on the closed chart and measurable. This supplies
the full-disk integrability contracts of the physical generalized
entropy theorem directly from smooth supported radial sources.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

local instance correctionDiskMeasureFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem correcting_radial_def (n : ℝ) (k l : ℝ→ℝ):
    correctingRadial n (fun t=> -response n k t) (fun t=> -response (3*n) l t)=
      fun x=> -leadingRadial n k x-leadingRadial (3*n) l x := by
  funext x
  unfold correctingRadial crossModeR leadingRadial harmonicJetR wave
  rw [show deriv (fun t=> -response n k t) x.1= -deriv (response n k) x.1 from deriv.neg,
    show deriv (fun t=> -response (3*n) l t) x.1= -deriv (response (3*n) l) x.1 from deriv.neg]
  ring

theorem correcting_angular_def (n : ℝ) (k l : ℝ→ℝ):
    correctingAngular n (fun t=> -response n k t) (fun t=> -response (3*n) l t)=
      fun x=> -leadingAngular n k x-leadingAngular (3*n) l x := by
  funext x
  unfold correctingAngular crossModeA leadingAngular harmonicJetA waveFlux wave
  ring

theorem correction_measure_jets {n : ℝ} {k l : ℝ→ℝ} (K : InteriorSource k) (L : InteriorSource l):
    AEMeasurable (correctingRadial n (fun t=> -response n k t) (fun t=> -response (3*n) l t)) diskMeasure ∧
      AEMeasurable (correctingAngular n (fun t=> -response n k t) (fun t=> -response (3*n) l t)) diskMeasure := by
  rw [correcting_radial_def,correcting_angular_def]
  exact ⟨((harmonic_radial_ae_measurable n K).neg.sub (harmonic_radial_ae_measurable (3*n) L)),
    ((harmonic_angular_measurable n K).neg.sub (harmonic_angular_measurable (3*n) L)).aemeasurable⟩

theorem correction_quad_integrable {n : ℝ} (N : 1<n) {k l : ℝ→ℝ}
    (K : InteriorSource k) (L : InteriorSource l):
    Integrable (fullQuad (correctingRadial n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
      (correctingAngular n (fun t=> -response n k t) (fun t=> -response (3*n) l t))) diskMeasure := by
  have N3:1<3*n:=by linarith
  have A:=(response_measured_quad_quartic N K).1
  have B:=(response_measured_quad_quartic N3 L).1
  have I:=corrected_quad_integrable (harmonic_radial_ae_measurable n K)
    (harmonic_angular_measurable n K).aemeasurable (harmonic_radial_ae_measurable (3*n) L)
    (harmonic_angular_measurable (3*n) L).aemeasurable A B 1
  apply I.congr
  apply ae_of_all;intro x
  rw [correcting_radial_def,correcting_angular_def]
  unfold fullQuad quadratic;ring

theorem actual_corrected_height_measurable {n : ℝ} {j k l : ℝ→ℝ}
    (J : InteriorSource j) (K : InteriorSource k) (L : InteriorSource l) (eps : ℝ):
    Measurable (correctedResponseHeight n j k l eps) := by
  have A:=response_measurable n J
  have B:=response_measurable n K
  have C:=response_measurable (3*n) L
  have P (n c : ℝ) (f : ℝ→ℝ) (F : Measurable f) : Measurable (fun x:ℝ×ℝ=>c*f x.1*cos (n*x.2)) :=
    (measurable_const.mul (F.comp measurable_fst)).mul (measurable_cos.comp (measurable_const.mul measurable_snd))
  exact ((P n eps (response n j) A).add (P n (-eps^3) (response n k) B)).add (P (3*n) (-eps^3) (response (3*n) l) C)


end AdS4CFT3.DiskQES.Angular
