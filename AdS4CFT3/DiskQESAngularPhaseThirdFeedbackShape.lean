import AdS4CFT3.DiskQESAngularPhaseThirdKernelVariation

/-!
# Actual cubic shape from the prescribed third bulk entropy derivative

The first entropy-force correction from the third derivative
is ½ T(h,h), represented by its true measured finite Fourier
source. Its actual Jacobi inverse is physical. Along the
three-coefficient feedback graph, the fully nonlinear third
force divided by ε² tends to that same quadratic leading
force, so it enters the genuine Euler residual at order ε³.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

def phaseThirdShape (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    (T : ι→ι→ι→ℝ) (h : ℝ→ℝ→ℝ) :=
  phaseFiniteLeading s n α (fun i t=>phaseThirdCoeff s n α f T h h i/2*f i t)

theorem phase_third_half_source (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    (T : ι→ι→ι→ℝ) (h : ℝ→ℝ→ℝ) (J : ∀i∈s,InteriorSource (f i)):
    ∀i∈s,InteriorSource (fun t=>phaseThirdCoeff s n α f T h h i/2*f i t) := by
  intro i I
  refine ⟨(J i I).continuous.const_mul _,?_⟩
  apply Set.Subset.trans ?_ (J i I).support
  apply closure_mono;intro t X
  change phaseThirdCoeff s n α f T h h i/2*f i t≠0 at X
  exact fun E=>X (by rw [E,mul_zero])

theorem phase_third_shape_physical (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    (T : ι→ι→ι→ℝ) (h : ℝ→ℝ→ℝ) (J : ∀i∈s,InteriorSource (f i)):
    PhysicalFiniteGraph (phaseThirdShape s n α f T h) :=
  phase_finite_leading_physical_graph s n α _ (phase_third_half_source s n α f T h J)

theorem phase_third_shape_jacobi (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    (T : ι→ι→ι→ℝ) (h : ℝ→ℝ→ℝ) (J : ∀i∈s,InteriorSource (f i)) {t : ℝ} (X : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    jacobiPDE (phaseThirdShape s n α f T h) t φ=phaseThirdForce s n α f T h h (t,φ)/2 := by
  unfold phaseThirdShape
  rw [phase_leading_jacobi_equation s n α _ (phase_third_half_source s n α f T h J) X φ]
  unfold phaseThirdForce phaseFiniteAffineForce
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl;intro i I;ring

def rescaledFeedbackMoment (n : ℕ) (α : ℝ) (f : ℝ→ℝ) (h k l : ℝ→ℝ→ℝ) (eps : ℝ) :=
  phaseMoment n α f h+eps*phaseMoment n α f k+eps^2*phaseMoment n α f l

theorem phase_feedback_moment_factor (n : ℕ) (α : ℝ) {f : ℝ→ℝ} (J : InteriorSource f)
    {h k l : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (K : PhysicalFiniteGraph k) (L : PhysicalFiniteGraph l) (eps : ℝ):
    phaseMoment n α f (feedbackGraph h k l eps)=eps*rescaledFeedbackMoment n α f h k l eps := by
  rw [phase_moment_feedback_graph n α J H K L eps];unfold rescaledFeedbackMoment;ring

def phaseRescaledThirdForce (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    (T : ι→ι→ι→ℝ) (h k l : ℝ→ℝ→ℝ) (eps : ℝ) (x : ℝ×ℝ) :=
  ∑i∈s,(∑j∈s,∑a∈s,T i j a*rescaledFeedbackMoment (n j) (α j) (f j) h k l eps*
    rescaledFeedbackMoment (n a) (α a) (f a) h k l eps)*phaseTest (n i) (α i) (f i) x

theorem phase_third_force_feedback_factor (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    (T : ι→ι→ι→ℝ) (J : ∀i∈s,InteriorSource (f i))
    {h k l : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (K : PhysicalFiniteGraph k) (L : PhysicalFiniteGraph l)
    (eps : ℝ) (x : ℝ×ℝ):
    phaseThirdForce s n α f T (feedbackGraph h k l eps) (feedbackGraph h k l eps) x=
      eps^2*phaseRescaledThirdForce s n α f T h k l eps x := by
  unfold phaseThirdForce phaseFiniteAffineForce phaseThirdCoeff phaseRescaledThirdForce phaseTest
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i I
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j J0
  apply Finset.sum_congr rfl;intro a A
  rw [phase_feedback_moment_factor (n j) (α j) (J j J0) H K L eps,
    phase_feedback_moment_factor (n a) (α a) (J a A) H K L eps];ring

theorem phase_third_force_feedback_limit (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    (T : ι→ι→ι→ℝ) (J : ∀i∈s,InteriorSource (f i))
    {h k l : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (K : PhysicalFiniteGraph k) (L : PhysicalFiniteGraph l)
    (x : ℝ×ℝ):
    Tendsto (fun eps:ℝ=>phaseThirdForce s n α f T (feedbackGraph h k l eps) (feedbackGraph h k l eps) x/eps^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (phaseThirdForce s n α f T h h x)) := by
  have C:Continuous (fun eps:ℝ=>phaseRescaledThirdForce s n α f T h k l eps x):=by
    unfold phaseRescaledThirdForce rescaledFeedbackMoment
    fun_prop
  have E:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:={0}ᶜ)
  have Z:phaseRescaledThirdForce s n α f T h k l 0 x=phaseThirdForce s n α f T h h x:=by
    unfold phaseRescaledThirdForce rescaledFeedbackMoment phaseThirdForce phaseFiniteAffineForce phaseThirdCoeff phaseTest
    simp only [zero_mul,zero_pow (by norm_num : (2:ℕ)≠0),add_zero]
    apply Finset.sum_congr rfl;intro i I;ring
  rw [Z] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with eps X
  have A:eps≠0:=by simpa using X
  rw [phase_third_force_feedback_factor s n α f T J H K L eps x]
  field_simp [A]

#print axioms phase_third_shape_jacobi
#print axioms phase_third_force_feedback_limit
end AdS4CFT3.DiskQES.Angular
