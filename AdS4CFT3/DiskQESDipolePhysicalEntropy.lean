import AdS4CFT3.DiskQESDipoleMeasuredEnergy

/-!
# Actual finite physical-cutoff entropy for the corrected dipole

The exceptional dipole response, its exceptional first harmonic
correction and ordinary third harmonic correction are combined as
the true corrected geometric graph. All physical measured energy
and UV trace hypotheses follow from the actual weighted sources.
The true z-level cutoff entropy at each fixed positive epsilon
therefore has its exact renormalized finite value.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Dipole
open Harmonic RoughCutoff

def correctionR (k l : ℝ→ℝ) :=
  correctingRadial 1 (fun t=> -response k t) (fun t=> -Angular.response 3 l t)
def correctionA (k l : ℝ→ℝ) :=
  correctingAngular 1 (fun t=> -response k t) (fun t=> -Angular.response 3 l t)

theorem dipole_correctionR_def (k l : ℝ→ℝ):
    correctionR k l=fun x=> -leadingRadial k x-Harmonic.leadingRadial 3 l x := by
  funext x
  unfold correctionR correctingRadial crossModeR leadingRadial Harmonic.leadingRadial harmonicJetR wave
  rw [show deriv (fun t=> -response k t) x.1= -deriv (response k) x.1 from deriv.neg,
    show deriv (fun t=> -Angular.response 3 l t) x.1= -deriv (Angular.response 3 l) x.1 from deriv.neg]
  ring

theorem dipole_correctionA_def (k l : ℝ→ℝ):
    correctionA k l=fun x=> -leadingAngular k x-Harmonic.leadingAngular 3 l x := by
  funext x
  unfold correctionA correctingAngular crossModeA leadingAngular Harmonic.leadingAngular harmonicJetA waveFlux wave
  ring

theorem dipole_correction_jets_measured {k l : ℝ→ℝ} (K : Measurable k) (L : Measurable l):
    AEMeasurable (correctionR k l) diskMeasure ∧ AEMeasurable (correctionA k l) diskMeasure := by
  obtain ⟨A,B⟩:=measurable_dipole_jets K
  rw [dipole_correctionR_def,dipole_correctionA_def]
  exact ⟨(A.neg.sub (Angular.weighted_radial_measurable 3 (j:=l))).aemeasurable,
    (B.neg.sub (Angular.weighted_angular_measurable 3 L)).aemeasurable⟩

theorem dipole_correction_quad_measured {k l : ℝ→ℝ} (K : EndpointDipoleSource k)
    (L : Angular.EndpointWeightedSource 3 l) (MK : Measurable k) (ML : Measurable l):
    Integrable (fullQuad (correctionR k l) (correctionA k l)) diskMeasure := by
  obtain ⟨A,B⟩:=measurable_dipole_jets MK
  have C:=(dipole_measured_quad_quartic K MK).1
  have D:=Angular.weighted_quad_integrable (by norm_num:1<(3:ℝ)) L ML
  have I:=corrected_quad_integrable A.aemeasurable B.aemeasurable
    (Angular.weighted_radial_measurable 3 (j:=l)).aemeasurable (Angular.weighted_angular_measurable 3 ML).aemeasurable C D 1
  apply I.congr
  apply ae_of_all;intro x
  rw [dipole_correctionR_def,dipole_correctionA_def]
  unfold fullQuad quadratic;ring

theorem dipole_corrected_height_measurable {j k l : ℝ→ℝ} (J : Measurable j) (K : Measurable k) (L : Measurable l) (eps : ℝ):
    Measurable (correctedHeight j k l eps) := by
  have A:=(measurable_dipole_response J).1
  have B:=(measurable_dipole_response K).1
  have C:=Angular.measurable_weighted_response 3 L
  have P (n c : ℝ) (f : ℝ→ℝ) (F : Measurable f) : Measurable (fun x:ℝ×ℝ=>c*f x.1*cos (n*x.2)) :=
    (measurable_const.mul (F.comp measurable_fst)).mul (measurable_cos.comp (measurable_const.mul measurable_snd))
  have H:=((P 1 eps (response j) A).add (P 1 (-eps^3) (response k) B)).add
    (P 3 (-eps^3) (Angular.response 3 l) C)
  have E:correctedHeight j k l eps =
      (fun x:ℝ×ℝ=>eps*response j x.1*cos (1*x.2))+
      (fun x:ℝ×ℝ=> -eps^3*response k x.1*cos (1*x.2))+
      (fun x:ℝ×ℝ=> -eps^3*Angular.response 3 l x.1*cos (3*x.2)):=by
    funext x;unfold correctedHeight Angular.responseCombination
    simp only [Pi.add_apply,one_mul]
  rw [E];exact H

def correctedRadial (j k l : ℝ→ℝ) (eps : ℝ) (x : ℝ×ℝ) :=
  eps*(leadingRadial j x+eps^2*correctionR k l x)
def correctedAngular (j k l : ℝ→ℝ) (eps : ℝ) (x : ℝ×ℝ) :=
  eps*(leadingAngular j x+eps^2*correctionA k l x)
def source0 (j : ℝ→ℝ) := harmonicSourceValue 1 j (response j) (fun _=>0)
def source3 (j k l : ℝ→ℝ) := harmonicSourceValue 1 j (fun t=> -response k t) (fun t=> -Angular.response 3 l t)
def shapeEntropy (j k l : ℝ→ℝ) :=
  correctedShapeEntropy (leadingRadial j) (leadingAngular j) (correctionR k l) (correctionA k l) (source0 j) (source3 j k l)
def physicalEntropy (j k l : ℝ→ℝ) (eps p : ℝ) :=
  fullPhysicalArea p (correctedHeight j k l eps) (correctedRadial j k l eps) (correctedAngular j k l eps)/eps-
    2*π/(p*eps)+eps*source0 j+eps^3*source3 j k l

theorem dipole_weighted_finite_physical_entropy {j k l : ℝ→ℝ}
    (J : EndpointDipoleSource j) (K : EndpointDipoleSource k) (L : Angular.EndpointWeightedSource 3 l)
    (MJ : Measurable j) (MK : Measurable k) (ML : Measurable l) {eps : ℝ} (P : 0<eps):
    Tendsto (physicalEntropy j k l eps) (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+shapeEntropy j k l eps)) := by
  obtain ⟨C,C0,B⟩:=actual_dipole_corrected_uniform_bound J K L eps
  have T:=Angular.uniform_log_radius_trace (h:=correctedHeight j k l eps) C0 B
  have H:=dipole_corrected_height_measurable MJ MK ML eps
  obtain ⟨A0,B0⟩:=measurable_dipole_jets MJ
  obtain ⟨A3,B3⟩:=dipole_correction_jets_measured MK ML
  have I:=(dipole_measured_quad_quartic J MJ).1
  have I3:=dipole_correction_quad_measured K L MK ML
  have Q:=corrected_quad_integrable A0.aemeasurable B0.aemeasurable A3 B3 I I3 eps
  have G:Integrable (fullQuad (correctedRadial j k l eps) (correctedAngular j k l eps)) diskMeasure:=by
    apply (Q.const_mul (eps^2)).congr
    filter_upwards [ae_actual_depth] with x X
    unfold fullQuad correctedRadial correctedAngular quadratic;ring
  have D:=actual_nonradial_physical_finite_part H T G
  have E:fullAreaDefect (correctedRadial j k l eps) (correctedAngular j k l eps) 1=
    correctedAreaDefect (leadingRadial j) (leadingAngular j) (correctionR k l) (correctionA k l) eps:=by
    unfold correctedAreaDefect fullAreaDefect correctedRadial correctedAngular;simp
  rw [E] at D
  have F:=((D.div_const eps).add_const (eps*source0 j)).add_const (eps^3*source3 j k l)
  have V0: -2*π/eps+shapeEntropy j k l eps=
    (-2*π+correctedAreaDefect (leadingRadial j) (leadingAngular j) (correctionR k l) (correctionA k l) eps)/eps+
    eps*source0 j+eps^3*source3 j k l:=by unfold shapeEntropy correctedShapeEntropy;ring
  rw [V0]
  apply F.congr
  intro p;unfold physicalEntropy;ring

theorem actual_generated_dipole_physical_entropy {j : ℝ→ℝ} (J : Angular.InteriorSource j) {eps : ℝ} (P : 0<eps):
    Tendsto (physicalEntropy j (generatedOne j) (generatedThree j) eps) (𝓝[>] (0:ℝ))
      (𝓝 (-2*π/eps+shapeEntropy j (generatedOne j) (generatedThree j) eps)) := by
  obtain ⟨K,L⟩:=dipole_actual_generated_endpoints J
  obtain ⟨MK,ML⟩:=measurable_dipole_generated J
  exact dipole_weighted_finite_physical_entropy (compact_dipole_endpoints J) K L J.continuous.measurable MK ML P

#print axioms actual_generated_dipole_physical_entropy
end AdS4CFT3.DiskQES.Dipole
