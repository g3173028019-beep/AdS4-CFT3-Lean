import AdS4CFT3.DiskQESAngularPhaseFiniteThirdKernel

/-!
# Exact bulk entropy variation including an explicit third derivative

The smooth-state model includes the affine force, symmetric
Hessian, and specified symmetric trilinear shape functional.
The actual measured finite Fourier moments give the exact
cubic affine-path identity. In particular the true nonlinear
entropy force is F+Kh+½T(h,h); its second shape derivative
is not discarded. This isolates the additional physical
input required beyond a quadratic bulk entropy model.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

theorem phase_third_pair_path (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    {T : ι→ι→ι→ℝ} (S : SymmetricThirdKernel s T) (J : ∀i∈s,InteriorSource (f i))
    {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) (a : ℝ):
    phaseThirdPair s n α f T (phaseAffinePath h g a) (phaseAffinePath h g a) (phaseAffinePath h g a)=
      phaseThirdPair s n α f T h h h+3*a*phaseThirdPair s n α f T g h h+
      3*a^2*phaseThirdPair s n α f T h g g+a^3*phaseThirdPair s n α f T g g g := by
  let p:=phaseThirdPair s n α f T
  have E:p (phaseAffinePath h g a) (phaseAffinePath h g a) (phaseAffinePath h g a)=
      p h h h+a*p g h h+a*p h g h+a*p h h g+
      a^2*p g g h+a^2*p g h g+a^2*p h g g+a^3*p g g g:=by
    unfold p phaseThirdPair
    simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i I
    apply Finset.sum_congr rfl;intro j J0
    apply Finset.sum_congr rfl;intro k K
    rw [phase_moment_affine_path (n i) (α i) (J i I) H G a,
      phase_moment_affine_path (n j) (α j) (J j J0) H G a,
      phase_moment_affine_path (n k) (α k) (J k K) H G a];ring
  unfold p at E
  rw [E,phase_third_pair_swap12 s n α f S h g h,
    phase_third_pair_swap23 s n α f S h h g,phase_third_pair_swap12 s n α f S h g h,
    phase_third_pair_swap23 s n α f S g g h,phase_third_pair_swap12 s n α f S g h g];ring

def phaseCubicBulkEntropy (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (T : ι→ι→ι→ℝ) (F : ℝ×ℝ→ℝ) (h : ℝ→ℝ→ℝ) :=
  phaseQuadraticBulkEntropy s n α f M F h+phaseThirdPair s n α f T h h h/6

theorem phase_cubic_bulk_entropy_exact_path (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) {T : ι→ι→ι→ℝ}
    (SM : ∀i∈s,∀k∈s,M i k=M k i) (ST : SymmetricThirdKernel s T)
    (J : ∀i∈s,InteriorSource (f i)) {F : ℝ×ℝ→ℝ}
    {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g)
    (I : Integrable (fun x=>F x*measuredGraphHeight h x) diskMeasure)
    (K : Integrable (fun x=>F x*measuredGraphHeight g x) diskMeasure) (a : ℝ):
    phaseCubicBulkEntropy s n α f M T F (phaseAffinePath h g a)=
      phaseCubicBulkEntropy s n α f M T F h+
      a*(affineSourceValue F g+affineSourceValue (phaseHessianForce s n α f M h) g+
        affineSourceValue (phaseThirdForce s n α f T h h) g/2)+
      a^2*(phaseHessianPair s n α f M g g/2+phaseThirdPair s n α f T h g g/2)+
      a^3*phaseThirdPair s n α f T g g g/6 := by
  unfold phaseCubicBulkEntropy
  rw [phase_quadratic_entropy_exact_path s n α f M SM J H G I K a,
    phase_third_pair_path s n α f ST J H G a,
    phase_third_force_actual_pair s n α f T J h h G]
  ring

theorem phase_cubic_bulk_entropy_first_variation (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) {T : ι→ι→ι→ℝ}
    (SM : ∀i∈s,∀k∈s,M i k=M k i) (ST : SymmetricThirdKernel s T)
    (J : ∀i∈s,InteriorSource (f i)) {F : ℝ×ℝ→ℝ}
    {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g)
    (I : Integrable (fun x=>F x*measuredGraphHeight h x) diskMeasure)
    (K : Integrable (fun x=>F x*measuredGraphHeight g x) diskMeasure):
    HasDerivAt (fun a=>phaseCubicBulkEntropy s n α f M T F (phaseAffinePath h g a))
      (affineSourceValue F g+affineSourceValue (phaseHessianForce s n α f M h) g+
        affineSourceValue (phaseThirdForce s n α f T h h) g/2) 0 := by
  let B:=affineSourceValue F g+affineSourceValue (phaseHessianForce s n α f M h) g+
        affineSourceValue (phaseThirdForce s n α f T h h) g/2
  let C:=phaseHessianPair s n α f M g g/2+phaseThirdPair s n α f T h g g/2
  let D:=phaseThirdPair s n α f T g g g/6
  have A:=hasDerivAt_id' (0:ℝ)
  have E:=(((A.mul_const B).const_add (phaseCubicBulkEntropy s n α f M T F h)).fun_add
    ((A.fun_pow 2).mul_const C)).fun_add ((A.fun_pow 3).mul_const D)
  norm_num at E
  apply E.congr_of_eventuallyEq
  exact Eventually.of_forall fun a=>by
    dsimp only []
    rw [phase_cubic_bulk_entropy_exact_path s n α f M SM ST J H G I K a]
    unfold B C D;ring

#print axioms phase_third_pair_path
#print axioms phase_cubic_bulk_entropy_exact_path
#print axioms phase_cubic_bulk_entropy_first_variation
end AdS4CFT3.DiskQES.Angular
