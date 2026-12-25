import AdS4CFT3.DiskQESAngularPhaseFiniteHessian

/-!
# Exact shape variation of the finite-rank physical bulk entropy Hessian

The actual measured shape moments are linear in a physical
shape perturbation. The finite-rank symmetric Hessian gives
the exact quadratic bulk-entropy variation, with its first
derivative equal to the full affine plus nonlocal feedback
source. The quadratic coefficient is half the physical Hessian
pair of the test graph. This is a literal shape-functional
identity, not an assumed stationary equation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

def phaseAffinePath (h g : ℝ→ℝ→ℝ) (a : ℝ) (t φ : ℝ) := h t φ+a*g t φ

theorem phase_moment_affine_path (n : ℕ) (α : ℝ) {j : ℝ→ℝ} (J : InteriorSource j)
    {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) (a : ℝ):
    phaseMoment n α j (phaseAffinePath h g a)=phaseMoment n α j h+a*phaseMoment n α j g := by
  have I:=phase_test_height_integrable n α J H
  have K:=phase_test_height_integrable n α J G
  have E:(fun x=>phaseTest n α j x*measuredGraphHeight (phaseAffinePath h g a) x)=
      fun x=>phaseTest n α j x*measuredGraphHeight h x+
        a*(phaseTest n α j x*measuredGraphHeight g x):=by
    funext x;unfold phaseAffinePath measuredGraphHeight;ring
  unfold phaseMoment
  rw [E,integral_add I (K.const_mul a),integral_const_mul]

theorem phase_hessian_pair_path (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (S : ∀i∈s,∀k∈s,M i k=M k i)
    (J : ∀i∈s,InteriorSource (j i))
    {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) (a : ℝ):
    phaseHessianPair s n α j M (phaseAffinePath h g a) (phaseAffinePath h g a)=
      phaseHessianPair s n α j M h h+
      2*a*phaseHessianPair s n α j M g h+a^2*phaseHessianPair s n α j M g g := by
  let p:=phaseHessianPair s n α j M
  have E:p (phaseAffinePath h g a) (phaseAffinePath h g a)=p h h+a*p h g+a*p g h+a^2*p g g:=by
    unfold p phaseHessianPair
    simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i I
    apply Finset.sum_congr rfl;intro k K
    rw [phase_moment_affine_path (n i) (α i) (J i I) H G a,phase_moment_affine_path (n k) (α k) (J k K) H G a];ring
  unfold p at E
  rw [E,phase_hessian_pair_symmetric s n α j M S h g];ring

theorem phase_affine_path_source {F : ℝ×ℝ→ℝ} {h g : ℝ→ℝ→ℝ}
    (I : Integrable (fun x=>F x*measuredGraphHeight h x) diskMeasure)
    (K : Integrable (fun x=>F x*measuredGraphHeight g x) diskMeasure) (a : ℝ):
    affineSourceValue F (phaseAffinePath h g a)=affineSourceValue F h+a*affineSourceValue F g := by
  have E:(fun x=>F x*measuredGraphHeight (phaseAffinePath h g a) x)=
      fun x=>F x*measuredGraphHeight h x+a*(F x*measuredGraphHeight g x):=by
    funext x;unfold phaseAffinePath measuredGraphHeight;ring
  unfold affineSourceValue
  rw [E,integral_add I (K.const_mul a),integral_const_mul]

def phaseQuadraticBulkEntropy (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (F : ℝ×ℝ→ℝ) (h : ℝ→ℝ→ℝ) :=
  affineSourceValue F h+phaseHessianPair s n α j M h h/2

theorem phase_quadratic_entropy_exact_path (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (S : ∀i∈s,∀k∈s,M i k=M k i) (J : ∀i∈s,InteriorSource (j i))
    {F : ℝ×ℝ→ℝ} {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g)
    (I : Integrable (fun x=>F x*measuredGraphHeight h x) diskMeasure)
    (K : Integrable (fun x=>F x*measuredGraphHeight g x) diskMeasure) (a : ℝ):
    phaseQuadraticBulkEntropy s n α j M F (phaseAffinePath h g a)=
      phaseQuadraticBulkEntropy s n α j M F h+
      a*(affineSourceValue F g+affineSourceValue (phaseHessianForce s n α j M h) g)+
      a^2*phaseHessianPair s n α j M g g/2 := by
  unfold phaseQuadraticBulkEntropy
  rw [phase_affine_path_source I K,phase_hessian_pair_path s n α j M S J H G,
    phase_hessian_pair_actual_source s n α j M J h G]
  ring

theorem phase_quadratic_entropy_first_variation (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (S : ∀i∈s,∀k∈s,M i k=M k i) (J : ∀i∈s,InteriorSource (j i))
    {F : ℝ×ℝ→ℝ} {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g)
    (I : Integrable (fun x=>F x*measuredGraphHeight h x) diskMeasure)
    (K : Integrable (fun x=>F x*measuredGraphHeight g x) diskMeasure):
    HasDerivAt (fun a=>phaseQuadraticBulkEntropy s n α j M F (phaseAffinePath h g a))
      (affineSourceValue F g+affineSourceValue (phaseHessianForce s n α j M h) g) 0 := by
  let B:=affineSourceValue F g+affineSourceValue (phaseHessianForce s n α j M h) g
  let C:=phaseHessianPair s n α j M g g
  have D:=hasDerivAt_id' (0:ℝ)
  have E:=((D.mul_const B).const_add (phaseQuadraticBulkEntropy s n α j M F h)).fun_add ((D.fun_pow 2).mul_const (C/2))
  norm_num at E
  apply E.congr_of_eventuallyEq
  exact Eventually.of_forall fun a=>by dsimp only [];rw [phase_quadratic_entropy_exact_path s n α j M S J H G I K a];unfold B C;ring

#print axioms phase_quadratic_entropy_exact_path
#print axioms phase_quadratic_entropy_first_variation
end AdS4CFT3.DiskQES.Angular
