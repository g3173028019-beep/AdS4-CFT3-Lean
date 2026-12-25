import AdS4CFT3.DiskQESAngularWeightedRimTrace
import AdS4CFT3.DiskQESAngularWeightedMeasuredEnergy

/-!
# Actual renormalized entropy of the noncompact harmonic correction

The true z-level regulator is evaluated with the weighted measured
Green response, not with a substitute compact deformation. The exact
finite physical-cutoff entropy is valid for every fixed positive
semiclassical coupling; all geometric energy and cutoff trace
hypotheses of the physical area theorem have been derived.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic RoughCutoff

theorem physical_weighted_corrected_harmonic_entropy {n : ℝ} (N : 1<n) {j k l : ℝ→ℝ}
    (J : InteriorSource j) (K : EndpointWeightedSource n k) (L : EndpointWeightedSource (3*n) l) {eps : ℝ} (P : 0<eps)
    (H : Measurable (correctedResponseHeight n j k l eps))
    (AP : AEMeasurable (leadingRadial n j) diskMeasure)
    (AQ : AEMeasurable (leadingAngular n j) diskMeasure)
    (AR : AEMeasurable (correctingRadial n (fun t=> -response n k t) (fun t=> -response (3*n) l t)) diskMeasure)
    (AS : AEMeasurable (correctingAngular n (fun t=> -response n k t) (fun t=> -response (3*n) l t)) diskMeasure)
    (I : Integrable (fullQuad (leadingRadial n j) (leadingAngular n j)) diskMeasure)
    (I3 : Integrable (fullQuad (correctingRadial n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
      (correctingAngular n (fun t=> -response n k t) (fun t=> -response (3*n) l t))) diskMeasure):
    Tendsto (correctedPhysicalEntropy n j k l eps) (𝓝[>] (0:ℝ))
      (𝓝 (-2*π/eps+correctedShapeEntropy (leadingRadial n j) (leadingAngular n j)
        (correctingRadial n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
        (correctingAngular n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
        (harmonicSourceValue n j (response n j) (fun _=>0))
        (harmonicSourceValue n j (fun t=> -response n k t) (fun t=> -response (3*n) l t)) eps)) := by
  obtain ⟨C,C0,B⟩:=weighted_corrected_uniform_bound N J K L eps
  have T:=uniform_log_radius_trace (h:=correctedResponseHeight n j k l eps) C0 B
  have Q:=corrected_quad_integrable AP AQ AR AS I I3 eps
  have G : Integrable (fullQuad (correctedResponseRadial n j k l eps) (correctedResponseAngular n j k l eps)) diskMeasure := by
    apply (Q.const_mul (eps^2)).congr
    filter_upwards [ae_actual_depth] with x X
    unfold fullQuad correctedResponseRadial correctedResponseAngular quadratic;ring
  have D:=actual_nonradial_physical_finite_part H T G
  have E:fullAreaDefect (correctedResponseRadial n j k l eps) (correctedResponseAngular n j k l eps) 1=
    correctedAreaDefect (leadingRadial n j) (leadingAngular n j)
      (correctingRadial n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
      (correctingAngular n (fun t=> -response n k t) (fun t=> -response (3*n) l t)) eps:=by
    unfold correctedAreaDefect fullAreaDefect correctedResponseRadial correctedResponseAngular;simp
  rw [E] at D
  have F:=((D.div_const eps).add_const (eps*harmonicSourceValue n j (response n j) (fun _=>0))).add_const
    (eps^3*harmonicSourceValue n j (fun t=> -response n k t) (fun t=> -response (3*n) l t))
  have V0: -2*π/eps+correctedShapeEntropy (leadingRadial n j) (leadingAngular n j)
      (correctingRadial n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
      (correctingAngular n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
      (harmonicSourceValue n j (response n j) (fun _=>0))
      (harmonicSourceValue n j (fun t=> -response n k t) (fun t=> -response (3*n) l t)) eps=
      (-2*π+correctedAreaDefect (leadingRadial n j) (leadingAngular n j)
      (correctingRadial n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
      (correctingAngular n (fun t=> -response n k t) (fun t=> -response (3*n) l t)) eps)/eps+
      eps*harmonicSourceValue n j (response n j) (fun _=>0)+eps^3*harmonicSourceValue n j
      (fun t=> -response n k t) (fun t=> -response (3*n) l t):=by unfold correctedShapeEntropy;ring
  rw [V0]
  apply F.congr
  intro p;unfold correctedPhysicalEntropy
  ring

theorem actual_weighted_corrected_physical_entropy {n : ℝ} (N : 1<n) {j k l : ℝ→ℝ}
    (J : InteriorSource j) (K : EndpointWeightedSource n k) (L : EndpointWeightedSource (3*n) l)
    (MK : Measurable k) (ML : Measurable l)
    {eps : ℝ} (P : 0<eps):
    Tendsto (correctedPhysicalEntropy n j k l eps) (𝓝[>] (0:ℝ))
      (𝓝 (-2*π/eps+correctedShapeEntropy (leadingRadial n j) (leadingAngular n j)
        (correctingRadial n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
        (correctingAngular n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
        (harmonicSourceValue n j (response n j) (fun _=>0))
        (harmonicSourceValue n j (fun t=> -response n k t) (fun t=> -response (3*n) l t)) eps)) :=
  physical_weighted_corrected_harmonic_entropy N J K L P (actual_weighted_corrected_height_measurable J.continuous.measurable MK ML eps)
    (harmonic_radial_ae_measurable n J) (harmonic_angular_measurable n J).aemeasurable
    (weighted_correction_measure_jets (n:=n) MK ML).1 (weighted_correction_measure_jets (n:=n) MK ML).2
    (response_measured_quad_quartic N J).1 (weighted_correction_quad_integrable N K L MK ML)

#print axioms actual_weighted_corrected_physical_entropy
end AdS4CFT3.DiskQES.Angular
