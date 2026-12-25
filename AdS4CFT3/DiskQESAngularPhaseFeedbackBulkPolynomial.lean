import AdS4CFT3.DiskQESAngularPhaseFeedbackPhysicalEntropy

/-!
# Exact bulk generalized-entropy polynomial on the feedback shape

The true measured affine part is linear in εh+ε²k+ε³l.
The symmetric finite-rank nonlocal entropy Hessian gives
the exact six-degree polynomial, retaining the cubic
Hessian feedback term 〈h,Kk〉 and higher-order terms.
This is the actual specified bulk shape entropy along
the genuine nonradial QES feedback graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

theorem feedback_affine_source_exact {F : ℝ×ℝ→ℝ} {h k l : ℝ→ℝ→ℝ}
    (H : Integrable (fun x=>F x*measuredGraphHeight h x) diskMeasure)
    (K : Integrable (fun x=>F x*measuredGraphHeight k x) diskMeasure)
    (L : Integrable (fun x=>F x*measuredGraphHeight l x) diskMeasure) (eps : ℝ):
    affineSourceValue F (feedbackGraph h k l eps)=
      eps*affineSourceValue F h+eps^2*affineSourceValue F k+eps^3*affineSourceValue F l := by
  have E:(fun x=>F x*measuredGraphHeight (feedbackGraph h k l eps) x)=
      fun x=>eps*(F x*measuredGraphHeight h x)+eps^2*(F x*measuredGraphHeight k x)+eps^3*(F x*measuredGraphHeight l x):=by
    funext x;unfold measuredGraphHeight feedbackGraph;ring
  have I0:Integrable (fun x=>eps*(F x*measuredGraphHeight h x)+eps^2*(F x*measuredGraphHeight k x)) diskMeasure:=
    (H.const_mul eps).add (K.const_mul (eps^2))
  unfold affineSourceValue
  rw [E,integral_add I0 (L.const_mul (eps^3)),integral_add (H.const_mul eps) (K.const_mul (eps^2))]
  simp_rw [integral_const_mul]

theorem feedback_hessian_pair_exact (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (S : ∀i∈s,∀a∈s,M i a=M a i) (J : ∀i∈s,InteriorSource (j i))
    {h k l : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (K : PhysicalFiniteGraph k) (L : PhysicalFiniteGraph l) (eps : ℝ):
    phaseHessianPair s n α j M (feedbackGraph h k l eps) (feedbackGraph h k l eps)=
      eps^2*phaseHessianPair s n α j M h h+2*eps^3*phaseHessianPair s n α j M h k+
      eps^4*(phaseHessianPair s n α j M k k+2*phaseHessianPair s n α j M h l)+
      2*eps^5*phaseHessianPair s n α j M k l+eps^6*phaseHessianPair s n α j M l l := by
  let p:=phaseHessianPair s n α j M
  have E:p (feedbackGraph h k l eps) (feedbackGraph h k l eps)=
      eps^2*p h h+eps^3*p h k+eps^4*p h l+eps^3*p k h+eps^4*p k k+eps^5*p k l+
      eps^4*p l h+eps^5*p l k+eps^6*p l l:=by
    unfold p phaseHessianPair
    simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i I
    apply Finset.sum_congr rfl;intro a A
    rw [phase_moment_feedback_graph (n i) (α i) (J i I) H K L eps,
      phase_moment_feedback_graph (n a) (α a) (J a A) H K L eps];ring
  change p (feedbackGraph h k l eps) (feedbackGraph h k l eps)=_
  rw [E]
  unfold p
  rw [phase_hessian_pair_symmetric s n α j M S k h,
    phase_hessian_pair_symmetric s n α j M S l h,phase_hessian_pair_symmetric s n α j M S l k];ring

theorem feedback_bulk_entropy_cubic_limit (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (S : ∀i∈s,∀a∈s,M i a=M a i) (J : ∀i∈s,InteriorSource (j i))
    {h k l : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (K : PhysicalFiniteGraph k) (L : PhysicalFiniteGraph l)
    {F : ℝ×ℝ→ℝ}
    (I : Integrable (fun x=>F x*measuredGraphHeight h x) diskMeasure)
    (IK : Integrable (fun x=>F x*measuredGraphHeight k x) diskMeasure)
    (IL : Integrable (fun x=>F x*measuredGraphHeight l x) diskMeasure):
    Tendsto (fun eps:ℝ=>(phaseQuadraticBulkEntropy s n α j M F (feedbackGraph h k l eps)-
      eps*affineSourceValue F h-eps^2*(affineSourceValue F k+phaseHessianPair s n α j M h h/2))/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 (affineSourceValue F l+phaseHessianPair s n α j M h k)) := by
  let G:=fun eps:ℝ=>affineSourceValue F l+phaseHessianPair s n α j M h k+
    eps*(phaseHessianPair s n α j M k k/2+phaseHessianPair s n α j M h l)+
    eps^2*phaseHessianPair s n α j M k l+eps^3*phaseHessianPair s n α j M l l/2
  have C:Continuous G:=by unfold G;fun_prop
  have A:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:={0}ᶜ)
  have L0:G 0=affineSourceValue F l+phaseHessianPair s n α j M h k:=by unfold G;norm_num
  rw [L0] at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with eps Z
  have O:eps≠0:=by simpa using Z
  unfold phaseQuadraticBulkEntropy G
  rw [feedback_affine_source_exact I IK IL,feedback_hessian_pair_exact s n α j M S J H K L eps]
  field_simp [O] <;>ring

#print axioms feedback_hessian_pair_exact
#print axioms feedback_bulk_entropy_cubic_limit
end AdS4CFT3.DiskQES.Angular
