import AdS4CFT3.DiskQESAngularActualPhaseThirdFeedbackQES

/-!
# Genuine third bulk shape entropy on the physical feedback graph

The actual smooth-state trilinear bulk entropy term contributes
⅙ T(h,h,h) to the cubic shape entropy, independent of the
second and third correcting shapes at this order. This is
derived from the full measured trilinear functional and its
exact factorization on εh+ε²k+ε³l. The additional bulk term
does not change the geometric physical-z cutoff subtraction.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

def phaseRescaledThirdPair (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (T : ι→ι→ι→ℝ) (h k l : ℝ→ℝ→ℝ) (eps : ℝ) :=
  ∑i∈s,∑a∈s,∑b∈s,T i a b*rescaledFeedbackMoment (n i) (α i) (j i) h k l eps*
    rescaledFeedbackMoment (n a) (α a) (j a) h k l eps*
    rescaledFeedbackMoment (n b) (α b) (j b) h k l eps

theorem phase_third_pair_feedback_factor (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (T : ι→ι→ι→ℝ) (J : ∀i∈s,InteriorSource (j i))
    {h k l : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (K : PhysicalFiniteGraph k) (L : PhysicalFiniteGraph l) (eps : ℝ):
    phaseThirdPair s n α j T (feedbackGraph h k l eps) (feedbackGraph h k l eps) (feedbackGraph h k l eps)=
      eps^3*phaseRescaledThirdPair s n α j T h k l eps := by
  unfold phaseThirdPair phaseRescaledThirdPair
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i I
  apply Finset.sum_congr rfl;intro a A
  apply Finset.sum_congr rfl;intro b B
  rw [phase_feedback_moment_factor (n i) (α i) (J i I) H K L eps,
    phase_feedback_moment_factor (n a) (α a) (J a A) H K L eps,
    phase_feedback_moment_factor (n b) (α b) (J b B) H K L eps];ring

theorem phase_third_pair_feedback_limit (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (T : ι→ι→ι→ℝ) (J : ∀i∈s,InteriorSource (j i))
    {h k l : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (K : PhysicalFiniteGraph k) (L : PhysicalFiniteGraph l):
    Tendsto (fun eps:ℝ=>phaseThirdPair s n α j T (feedbackGraph h k l eps)
      (feedbackGraph h k l eps) (feedbackGraph h k l eps)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 (phaseThirdPair s n α j T h h h)) := by
  have C:Continuous (fun eps:ℝ=>phaseRescaledThirdPair s n α j T h k l eps):=by
    unfold phaseRescaledThirdPair rescaledFeedbackMoment;fun_prop
  have E:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:={0}ᶜ)
  have Z:phaseRescaledThirdPair s n α j T h k l 0=phaseThirdPair s n α j T h h h:=by
    unfold phaseRescaledThirdPair rescaledFeedbackMoment phaseThirdPair
    simp only [zero_mul,zero_pow (by norm_num : (2:ℕ)≠0),add_zero]
  rw [Z] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with eps X
  have A:eps≠0:=by simpa using X
  rw [phase_third_pair_feedback_factor s n α j T J H K L eps]
  field_simp [A]

def phaseThirdFeedbackShapeEntropy (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (T : ι→ι→ι→ℝ) (F : ℝ×ℝ→ℝ) (h : ℝ→ℝ→ℝ) (eps : ℝ) :=
  phaseFeedbackShapeEntropy s n α j M F h eps+phaseThirdPair s n α j T h h h/6

def phaseThirdFeedbackPhysicalEntropy (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (T : ι→ι→ι→ℝ) (F : ℝ×ℝ→ℝ) (h : ℝ→ℝ→ℝ) (eps p : ℝ) :=
  phaseFeedbackPhysicalEntropy s n α j M F h eps p+phaseThirdPair s n α j T h h h/6

theorem phase_actual_third_feedback_physical_entropy (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (T : ι→ι→ι→ℝ) (F : ℝ×ℝ→ℝ) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {eps : ℝ}
    (P : 0<eps):
    Tendsto (phaseThirdFeedbackPhysicalEntropy s n α j M T F h eps) (𝓝[>] (0:ℝ))
      (𝓝 (-2*π/eps+phaseThirdFeedbackShapeEntropy s n α j M T F h eps)) := by
  have A:=(phase_actual_feedback_physical_entropy s n α j M F H P).add_const (phaseThirdPair s n α j T h h h/6)
  unfold phaseThirdFeedbackPhysicalEntropy phaseThirdFeedbackShapeEntropy
  simpa only [add_assoc] using A

theorem phase_third_feedback_stationary_cubic_coefficient (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (T : ι→ι→ι→ℝ) (J : ∀i∈s,InteriorSource (j i))
    {h k l : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (K : PhysicalFiniteGraph k) (L : PhysicalFiniteGraph l)
    (F : ℝ×ℝ→ℝ)
    (E : Tendsto (fun eps:ℝ=>(phaseFeedbackShapeEntropy s n α j M F (feedbackGraph h k l eps) eps+
      eps*graphQuadValue h-eps^2*phaseHessianPair s n α j M h h/2)/eps^3)
      (𝓝[>] (0:ℝ)) (𝓝 (-(graphQuadValue k+graphQuarticValue h)))):
    Tendsto (fun eps:ℝ=>(phaseThirdFeedbackShapeEntropy s n α j M T F (feedbackGraph h k l eps) eps+
      eps*graphQuadValue h-eps^2*phaseHessianPair s n α j M h h/2)/eps^3)
      (𝓝[>] (0:ℝ)) (𝓝 (-(graphQuadValue k+graphQuarticValue h)+phaseThirdPair s n α j T h h h/6)) := by
  have A:=((phase_third_pair_feedback_limit s n α j T J H K L).div_const 6).mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  apply (E.add A).congr
  intro eps;unfold phaseThirdFeedbackShapeEntropy;ring

#print axioms phase_third_pair_feedback_limit
#print axioms phase_actual_third_feedback_physical_entropy
#print axioms phase_third_feedback_stationary_cubic_coefficient
end AdS4CFT3.DiskQES.Angular
