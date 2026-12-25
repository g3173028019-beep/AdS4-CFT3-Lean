import AdS4CFT3.DiskQESAngularFiniteCorrectionMeasure

/-!
# Smooth supported harmonic QES: physical entropy with derived measurement conditions

For n≥2, a continuous compact-interior source j drives the explicit
Green response, and any two continuous compact-interior sources k,l
give the n/3n correction. All finite measured quadratic, quartic,
source and radial pairing integrability conditions and the true
uniform physical z-cutoff trace follow from these source hypotheses.
The exact finite physical-regulator entropy and cubic shape expansion
are then consequences, no longer separate regularity assumptions.
The k,l which cancel the actual nonlinear Euler residual are the
previously verified generated cubic source profiles, when supported
in the interior.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem zero_interior_source : InteriorSource (fun _ : ℝ=>0) := by
  constructor
  · exact continuous_const
  · simp [tsupport]

theorem response_zero (n : ℝ) : response n (fun _=>0)=(fun _=>0) := by
  funext t;unfold response fromRim toAxis;simp

theorem self_source_measure_integrable {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j):
    Integrable (projectedSourceCross n j (response n j) (fun _=>0)) diskMeasure := by
  have H:=projected_source_cross_measured_integrable N J J zero_interior_source
  have E: (fun t=>response (3*n) (fun _=>0) t)=(fun _=>0):=response_zero _
  rw [response_zero] at H
  apply H.neg.congr
  apply ae_of_all
  intro x;unfold projectedSourceCross crossModeR;simp

theorem actual_smooth_corrected_physical_entropy {n : ℝ} (N : 1<n) {j k l : ℝ→ℝ}
    (J : InteriorSource j) (K : InteriorSource k) (L : InteriorSource l)
    {eps : ℝ} (P : 0<eps):
    Tendsto (correctedPhysicalEntropy n j k l eps) (𝓝[>] (0:ℝ))
      (𝓝 (-2*π/eps+correctedShapeEntropy (leadingRadial n j) (leadingAngular n j)
        (correctingRadial n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
        (correctingAngular n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
        (harmonicSourceValue n j (response n j) (fun _=>0))
        (harmonicSourceValue n j (fun t=> -response n k t) (fun t=> -response (3*n) l t)) eps)) :=
  physical_corrected_harmonic_entropy N J K L P (actual_corrected_height_measurable J K L eps)
    (harmonic_radial_ae_measurable n J) (harmonic_angular_measurable n J).aemeasurable
    (correction_measure_jets (n:=n) K L).1 (correction_measure_jets (n:=n) K L).2
    (response_measured_quad_quartic N J).1 (correction_quad_integrable N K L)

theorem actual_smooth_corrected_cubic_entropy {n : ℕ} (N : 1<n) {j k l : ℝ→ℝ}
    (J : InteriorSource j) (K : InteriorSource k) (L : InteriorSource l):
    Tendsto (fun eps:ℝ=>(correctedShapeEntropy (leadingRadial n j) (leadingAngular n j)
      (correctingRadial n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
      (correctingAngular n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
      (harmonicSourceValue n j (response n j) (fun _=>0))
      (harmonicSourceValue n j (fun t=> -response n k t) (fun t=> -response (3*n) l t)) eps+
      eps*(∫x,fullQuad (leadingRadial n j) (leadingAngular n j) x ∂diskMeasure))/eps^3)
      (𝓝[>] (0:ℝ))
      (𝓝 (-(∫t in Ioo (0:ℝ) 1,harmonicQuartic n t (response n j t) (deriv (response n j) t)))) := by
  have N1:1<(n:ℝ):=by exact_mod_cast N
  have U:=physical_anchors N1 K
  have V: Tendsto (fun t=> -response n k t) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa using U.1.neg
  have W: Tendsto (fun t=> -response n k t) (𝓝[<] (1:ℝ)) (𝓝 0):=by simpa using U.2.neg
  exact harmonic_shape_entropy_cubic N J (fun t T=>(response_deriv n K T).neg.differentiableAt)
    V W (harmonic_radial_ae_measurable n J) (harmonic_angular_measurable n J).aemeasurable
    (correction_measure_jets (n:=n) K L).1 (correction_measure_jets (n:=n) K L).2
    (response_measured_quad_quartic N1 J).1 (correction_quad_integrable N1 K L)
    (response_measured_quad_quartic N1 J).2
    (self_source_measure_integrable N1 J) (projected_source_cross_measured_integrable N1 J K L)
    (radial_response_pair_integrable N1 J J) (actual_source_response_integrable N1 J J)
    (actual_neg_response_pair_integrable N1 J K) (actual_neg_source_response_integrable N1 J K)

#print axioms actual_smooth_corrected_cubic_entropy
end AdS4CFT3.DiskQES.Angular
