import AdS4CFT3.DiskQESAngularPhaseHessianVariation
import AdS4CFT3.DiskQESNonradialFeedbackGraphPolynomial
import AdS4CFT3.DiskQESAngularPhysicalGraphLinearClosure

/-!
# True nonradial Hessian feedback shape and full physical source

A prescribed finite-rank entropy Hessian evaluated on a
physical leading graph gives actual measured Fourier shape
moments and a proper zero/dipole/ordinary Jacobi inverse.
The three-coefficient physical feedback graph has genuine
energy and UV cubic trace; the state-dependent force is
its exact polynomial of the three true feedback sources.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

def phaseHessianShape (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (h : ℝ→ℝ→ℝ) :=
  phaseFiniteLeading s n α (fun i t=>phaseHessianCoeff s n α j M h i*j i t)

theorem phase_leading_jacobi_equation (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    jacobiPDE (phaseFiniteLeading s n α j) t φ=phaseFiniteAffineForce s n α j (t,φ) :=
  phase_finite_response_jacobi s n α j (fun i=>nonnegativeLeadingResponse (n i) (j i))
    (fun i I=>(actual_nonnegative_leading_mode (n i) (J i I)).physical.equation) T φ

theorem phase_hessian_shape_physical (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (h : ℝ→ℝ→ℝ) (J : ∀i∈s,InteriorSource (j i)):
    PhysicalFiniteGraph (phaseHessianShape s n α j M h) :=
  phase_finite_leading_physical_graph s n α _ (phase_hessian_force_source s n α j M h J)

theorem phase_hessian_shape_jacobi (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (h : ℝ→ℝ→ℝ) (J : ∀i∈s,InteriorSource (j i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    jacobiPDE (phaseHessianShape s n α j M h) t φ=phaseHessianForce s n α j M h (t,φ) :=
  phase_leading_jacobi_equation s n α _ (phase_hessian_force_source s n α j M h J) T φ

theorem physical_feedback_graph {h k l : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (K : PhysicalFiniteGraph k) (L : PhysicalFiniteGraph l) (eps : ℝ):
    PhysicalFiniteGraph (feedbackGraph h k l eps) :=
  physical_graph_add (physical_graph_add (physical_graph_scale eps H) (physical_graph_scale (eps^2) K))
    (physical_graph_scale (eps^3) L)

theorem phase_moment_feedback_graph (n : ℕ) (α : ℝ) {j : ℝ→ℝ} (J : InteriorSource j)
    {h k l : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (K : PhysicalFiniteGraph k) (L : PhysicalFiniteGraph l)
    (eps : ℝ):
    phaseMoment n α j (feedbackGraph h k l eps)=
      eps*phaseMoment n α j h+eps^2*phaseMoment n α j k+eps^3*phaseMoment n α j l := by
  have I:=phase_test_height_integrable n α J H
  have IK:=phase_test_height_integrable n α J K
  have IL:=phase_test_height_integrable n α J L
  have E:(fun x=>phaseTest n α j x*measuredGraphHeight (feedbackGraph h k l eps) x)=
      fun x=>eps*(phaseTest n α j x*measuredGraphHeight h x)+
        eps^2*(phaseTest n α j x*measuredGraphHeight k x)+eps^3*(phaseTest n α j x*measuredGraphHeight l x):=by
    funext x;unfold measuredGraphHeight feedbackGraph;ring
  unfold phaseMoment
  have I0:Integrable (fun x=>eps*(phaseTest n α j x*measuredGraphHeight h x)+eps^2*(phaseTest n α j x*measuredGraphHeight k x)) diskMeasure:=
    (I.const_mul eps).add (IK.const_mul (eps^2))
  rw [E,integral_add I0 (IL.const_mul (eps^3)),integral_add (I.const_mul eps) (IK.const_mul (eps^2))]
  simp_rw [integral_const_mul]

theorem phase_hessian_coeff_feedback_graph (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (J : ∀i∈s,InteriorSource (j i)) {h k l : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (K : PhysicalFiniteGraph k) (L : PhysicalFiniteGraph l) (eps : ℝ) (i : ι):
    phaseHessianCoeff s n α j M (feedbackGraph h k l eps) i=
      eps*phaseHessianCoeff s n α j M h i+eps^2*phaseHessianCoeff s n α j M k i+
      eps^3*phaseHessianCoeff s n α j M l i := by
  unfold phaseHessianCoeff
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro a A
  rw [phase_moment_feedback_graph (n a) (α a) (J a A) H K L eps];ring

theorem phase_hessian_force_feedback_graph (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (J : ∀i∈s,InteriorSource (j i)) {h k l : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (K : PhysicalFiniteGraph k) (L : PhysicalFiniteGraph l) (eps : ℝ) (x : ℝ×ℝ):
    phaseHessianForce s n α j M (feedbackGraph h k l eps) x=
      eps*phaseHessianForce s n α j M h x+eps^2*phaseHessianForce s n α j M k x+
      eps^3*phaseHessianForce s n α j M l x := by
  unfold phaseHessianForce phaseFiniteAffineForce
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i I
  rw [phase_hessian_coeff_feedback_graph s n α j M J H K L eps i];ring

#print axioms phase_hessian_shape_jacobi
#print axioms physical_feedback_graph
#print axioms phase_hessian_force_feedback_graph
end AdS4CFT3.DiskQES.Angular
