import AdS4CFT3.DiskQESAngularPhaseFiniteWeak
import AdS4CFT3.DiskQESAngularNonnegativeLeadingQuartic

/-!
# True full mixed quartic for arbitrary independent leading phases

The unshifted physical leading mode bounds both components
of the radial energy envelope: evaluate the quadratic density
at angular zero and at a quarter period, with the radial zero
mode treated separately. Every arbitrary phase has bounded
quadratic density by that same envelope. Finite sums therefore
have integrable true mixed quartic density, including all
sine/cosine and radial interference.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}
local instance phaseLeadingFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem unshifted_quad_envelope_bound (n : ℕ) (u : ℝ→ℝ) {C : ℝ} (C0 : 0≤C)
    (A : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (harmonicJetR n (deriv u)) (harmonicJetA n u) x≤C)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    modeWeakPair n u u t≤4*C := by
  have H:=A (t,0) T
  unfold fullQuad quadratic harmonicJetR harmonicJetA waveFlux wave at H
  simp at H
  by_cases E:n=0
  · subst n;unfold modeWeakPair;simp
    nlinarith only [H,C0]
  · have N:(n:ℝ)≠0:=by exact_mod_cast E
    have Q:=A (t,π/(2*(n:ℝ))) T
    have J:(n:ℝ)*(π/(2*(n:ℝ)))=π/2:=by field_simp [N]
    unfold fullQuad quadratic harmonicJetR harmonicJetA waveFlux wave at Q
    simp [J,Real.cos_pi_div_two,Real.sin_pi_div_two] at Q
    unfold modeWeakPair
    nlinarith only [H,Q]

theorem phase_leading_mode_quad_bound (n : ℕ) (α : ℝ) {j : ℝ→ℝ} (J : InteriorSource j):
    ∃C≥0,∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→
      fullQuad (phaseModeR n α (nonnegativeLeadingResponse n j))
        (phaseModeA n α (nonnegativeLeadingResponse n j)) x≤C := by
  obtain ⟨C,C0,H⟩:=nonnegative_mode_quad_bound n J
  refine ⟨2*C,by positivity,?_⟩
  intro x X
  have A:=unshifted_quad_envelope_bound n (nonnegativeLeadingResponse n j) C0 H X
  have B:=(phase_mode_quad_bound n α (nonnegativeLeadingResponse n j) X).2
  linarith only [A,B]

theorem phase_finite_leading_quad_bound (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)):
    ∃C≥0,∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→
      fullQuad (measuredGraphR (phaseFiniteLeading s n α j)) (measuredGraphA (phaseFiniteLeading s n α j)) x≤C := by
  let u:=fun i=>nonnegativeLeadingResponse (n i) (j i)
  let A:=fun i=>phaseModeR (n i) (α i) (u i)
  let B:=fun i=>phaseModeA (n i) (α i) (u i)
  have H (i:ι) (I:i∈s):∃D≥0,∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (A i) (B i) x≤D:=
    phase_leading_mode_quad_bound (n i) (α i) (J i I)
  obtain ⟨C,C0,HC⟩:=finite_quad_uniform_bound s A B H
  have U:∀i∈s,radialC2 (u i):=fun i I=>(actual_nonnegative_leading_mode (n i) (J i I)).physical.equation.jets
  refine ⟨C,C0,?_⟩
  intro x X
  obtain ⟨t,φ⟩:=x
  unfold measuredGraphR measuredGraphA phaseFiniteLeading fullQuad
  change quadratic t (graphRadial (phaseFiniteGraph s n α u) t φ)
    (graphAngular (phaseFiniteGraph s n α u) t φ)≤C
  rw [phase_finite_graph_radial s n α u U X φ,phase_finite_graph_angular s n α u]
  exact HC (t,φ) X

theorem phase_finite_leading_measured_quartic (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)):
    Integrable (fullQuartic (measuredGraphR (phaseFiniteLeading s n α j)) (measuredGraphA (phaseFiniteLeading s n α j))) diskMeasure := by
  let h:=phaseFiniteLeading s n α j
  have G:=phase_finite_leading_physical_graph s n α j J
  obtain ⟨C,C0,H⟩:=phase_finite_leading_quad_bound s n α j J
  have P0:AEMeasurable (fun x:ℝ×ℝ=>radialWeight x.1) diskMeasure:=
    (by unfold radialWeight AnnularRT.ang;fun_prop:Measurable (fun x:ℝ×ℝ=>radialWeight x.1)).aemeasurable
  have Q0:AEMeasurable (fun x:ℝ×ℝ=>angularWeight x.1) diskMeasure:=
    (by unfold angularWeight AnnularRT.ang;fun_prop:Measurable (fun x:ℝ×ℝ=>angularWeight x.1)).aemeasurable
  have M:AEMeasurable (fullQuad (measuredGraphR h) (measuredGraphA h)) diskMeasure:=by
    have A:=G.measuredR
    have B:=G.measuredA
    unfold fullQuad quadratic;fun_prop
  have P1:AEMeasurable (fun x:ℝ×ℝ=>x.1) diskMeasure:=measurable_fst.aemeasurable
  have M1:AEMeasurable (fun x:ℝ×ℝ=>x.1^2*(fullQuad (measuredGraphR h) (measuredGraphA h) x)^2/2) diskMeasure:=by fun_prop
  have M2:AEMeasurable (fullQuartic (measuredGraphR h) (measuredGraphA h)) diskMeasure:=by
    apply M1.congr
    filter_upwards [ae_actual_depth] with x X
    exact (actual_quad_quartic_relation X _ _).symm
  apply (integrable_const (C^2/2)).mono' M2.aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  have A:0≤fullQuad (measuredGraphR h) (measuredGraphA h) x:=quadratic_nonneg (Ioo_subset_Icc_self X) _ _
  have B:=H x X
  have E:x.1^2≤1:=pow_le_one₀ X.1.le X.2.le
  unfold fullQuartic
  rw [Real.norm_of_nonneg (quartic_nonneg _ _),actual_quad_quartic_relation X]
  change x.1^2*(fullQuad (measuredGraphR h) (measuredGraphA h) x)^2/2≤C^2/2
  have D:=mul_le_mul_of_nonneg_right E (sq_nonneg (fullQuad (measuredGraphR h) (measuredGraphA h) x))
  have L:=(sq_le_sq₀ A C0).mpr B
  nlinarith only [D,L]

#print axioms unshifted_quad_envelope_bound
#print axioms phase_finite_leading_measured_quartic
end AdS4CFT3.DiskQES.Angular
