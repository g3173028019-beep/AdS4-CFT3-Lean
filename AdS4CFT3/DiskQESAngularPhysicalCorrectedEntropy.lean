import AdS4CFT3.DiskQESAngularResponseGlobalTrace
import AdS4CFT3.DiskQESNonradialHarmonicOnShellEntropy
import AdS4CFT3.DiskQESNonradialPhysicalHarmonicCorrection

/-!
# The actual physical-cutoff corrected harmonic QES entropy

For the explicit normalized n and 3n Green responses the log-radius
correction has a verified uniform cubic UV anchor. The true cutoff
theorem therefore applies to the physical graph for each ε>0,
with no extra trace assumption. Its renormalized finite area is
the measured nonlinear defect minus 2π; after division by
ε=4G/L² and addition of the affine source term it is the finite
vacuum entropy plus the earlier corrected shape entropy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic RoughCutoff

def correctedResponseHeight (n : ℝ) (j k l : ℝ→ℝ) (eps : ℝ) (x : ℝ×ℝ) :=
  responseCombination eps n j x.1 x.2+
    responseCombination (-eps^3) n k x.1 x.2+
    responseCombination (-eps^3) (3*n) l x.1 x.2

def correctedResponseRadial (n : ℝ) (j k l : ℝ→ℝ) (eps : ℝ) (x : ℝ×ℝ) :=
  eps*(leadingRadial n j x+eps^2*correctingRadial n (fun t=> -response n k t) (fun t=> -response (3*n) l t) x)

def correctedResponseAngular (n : ℝ) (j k l : ℝ→ℝ) (eps : ℝ) (x : ℝ×ℝ) :=
  eps*(leadingAngular n j x+eps^2*correctingAngular n (fun t=> -response n k t) (fun t=> -response (3*n) l t) x)

theorem physical_response_trace {n : ℝ} (N : 1<n) {j k l : ℝ→ℝ}
    (J : InteriorSource j) (K : InteriorSource k) (L : InteriorSource l) (eps : ℝ):
    ∃m M C,∀φ,Trace (inverseRadiusRay (correctedResponseHeight n j k l eps) φ) 1 m M C := by
  obtain ⟨C,C0,B⟩:=corrected_response_uniform_bound N J K L eps
  exact ⟨exp (-C),exp C,exp C*C,uniform_log_radius_trace C0 B⟩

theorem actual_response_height_form (n : ℝ) (j k l : ℝ→ℝ) (eps t φ : ℝ):
    correctedResponseHeight n j k l eps (t,φ)=
      correctedGraph (pureMode n (response n j)) (cubicCorrection n k l) eps t φ := by
  unfold correctedResponseHeight responseCombination correctedGraph pureMode cubicCorrection singleMode
  ring

theorem actual_corrected_response_jets {n : ℝ} (N : 1<n) {j k l : ℝ→ℝ}
    (J : InteriorSource j) (K : InteriorSource k) (L : InteriorSource l) (eps : ℝ) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    correctedResponseRadial n j k l eps (t,φ)=
      graphRadial (correctedGraph (pureMode n (response n j)) (cubicCorrection n k l) eps) t φ ∧
    correctedResponseAngular n j k l eps (t,φ)=
      graphAngular (correctedGraph (pureMode n (response n j)) (cubicCorrection n k l) eps) t φ := by
  have A:=pure_mode_jets (n:=n) (response_radial_C2 N J)
  have B:=cubic_correction_jets N K L
  rw [physical_radial_derivative (A.p0 t T φ) (B.p0 t T φ),
    physical_angular_derivative (A.q0 t T φ) (B.q0 t T φ)]
  have E : graphRadial (cubicCorrection n k l) t φ=
      -(responseSlope n k t*cos (n*φ))-responseSlope (3*n) l t*cos (3*n*φ) :=
    (correction_radial_d n K L T φ).deriv
  have F : graphAngular (cubicCorrection n k l) t φ=
      n*response n k t*sin (n*φ)+(3*n)*response (3*n) l t*sin (3*n*φ) :=
    (correction_angular_first n k l t φ).deriv
  rw [E,F,pure_mode_radial (response_radial_C2 N J) T φ,pure_mode_angular]
  have N3:1<3*n:=by linarith
  constructor
  · unfold correctedResponseRadial leadingRadial correctingRadial crossModeR harmonicJetR wave
    simp only [mul_zero,zero_mul,add_zero]
    rw [show deriv (fun t=> -response n k t) t= -responseSlope n k t from ((response_deriv n K T).neg).deriv,
      show deriv (fun t=> -response (3*n) l t) t= -responseSlope (3*n) l t from ((response_deriv (3*n) L T).neg).deriv]
    ring
  · unfold correctedResponseAngular leadingAngular correctingAngular crossModeA harmonicJetA waveFlux wave
    simp

def correctedPhysicalEntropy (n : ℝ) (j k l : ℝ→ℝ) (eps p : ℝ) :=
  fullPhysicalArea p (correctedResponseHeight n j k l eps) (correctedResponseRadial n j k l eps)
    (correctedResponseAngular n j k l eps)/eps-2*π/(p*eps)+
    eps*harmonicSourceValue n j (response n j) (fun _=>0)+
    eps^3*harmonicSourceValue n j (fun t=> -response n k t) (fun t=> -response (3*n) l t)

theorem physical_corrected_harmonic_entropy {n : ℝ} (N : 1<n) {j k l : ℝ→ℝ}
    (J : InteriorSource j) (K : InteriorSource k) (L : InteriorSource l) {eps : ℝ} (P : 0<eps)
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
  obtain ⟨m,M,C,T⟩:=physical_response_trace N J K L eps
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

#print axioms physical_corrected_harmonic_entropy
end AdS4CFT3.DiskQES.Angular
