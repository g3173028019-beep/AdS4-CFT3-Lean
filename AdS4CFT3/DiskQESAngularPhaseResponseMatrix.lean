import AdS4CFT3.DiskQESAngularPhaseGreenScale
import AdS4CFT3.DiskQESAngularInfiniteWeakTrials
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Actual finite-dimensional bulk-shape susceptibility

A finite set of real Fourier tests determines a finite
matrix of measured physical Green response moments. This
is not an arbitrary similarity transform: each column is
the actual solution of the disk Jacobi boundary problem
for one entropy test source. Linear combinations produce
exactly the corresponding physical forcing and their
actual moment vector is the matrix times the coefficient
vector.
-/
noncomputable section
open Real Set Filter MeasureTheory Matrix
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def phaseResponseBasis (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (i : ι) :=
  phaseFiniteLeading {i} n α j

def phaseScaledResponse (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (c : ι→ℝ) :=
  phaseFiniteLeading Finset.univ n α (fun i t=>c i*j i t)

def phaseMomentVector (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (h : ℝ→ℝ→ℝ) (i : ι) :=
  phaseMoment (n i) (α i) (j i) h

def phaseResponseGram (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) : Matrix ι ι ℝ :=
  fun i k=>phaseMoment (n i) (α i) (j i) (phaseResponseBasis n α j k)

theorem phase_response_basis_physical (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (J : ∀i,InteriorSource (j i)) (i : ι):
    PhysicalFiniteGraph (phaseResponseBasis n α j i) :=
  phase_finite_leading_physical_graph {i} n α j (fun k _=>J k)

theorem phase_scaled_response_physical (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (J : ∀i,InteriorSource (j i)) (c : ι→ℝ):
    PhysicalFiniteGraph (phaseScaledResponse n α j c) :=
  phase_finite_leading_physical_graph Finset.univ n α _ (fun i _=>interior_source_scale (J i) (c i))

theorem phase_scaled_response_jacobi (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (J : ∀i,InteriorSource (j i))
    (c : ι→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    jacobiPDE (phaseScaledResponse n α j c) t φ=phaseFiniteAffineForce Finset.univ n α (fun i t=>c i*j i t) (t,φ) :=
  phase_leading_jacobi_equation Finset.univ n α _ (fun i _=>interior_source_scale (J i) (c i)) T φ

theorem phase_scaled_response_sum (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (c : ι→ℝ) (t φ : ℝ):
    phaseScaledResponse n α j c t φ=∑i,c i*phaseResponseBasis n α j i t φ := by
  unfold phaseScaledResponse phaseResponseBasis phaseFiniteLeading phaseFiniteGraph
  simp only [Finset.sum_singleton]
  apply Finset.sum_congr rfl;intro i I
  rw [nonnegative_leading_response_source_scale];ring

theorem phase_scaled_response_moments (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (J : ∀i,InteriorSource (j i)) (c : ι→ℝ):
    phaseMomentVector n α j (phaseScaledResponse n α j c)=(phaseResponseGram n α j).mulVec c := by
  funext i
  unfold phaseMomentVector phaseMoment
  have E:(fun x=>phaseTest (n i) (α i) (j i) x*measuredGraphHeight (phaseScaledResponse n α j c) x)=
      fun x=>∑k,c k*(phaseTest (n i) (α i) (j i) x*measuredGraphHeight (phaseResponseBasis n α j k) x):=by
    funext x;unfold measuredGraphHeight;rw [phase_scaled_response_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k K;ring
  rw [E,integral_finsetSum Finset.univ (fun k _=>(phase_test_height_integrable (n i) (α i) (J i)
    (phase_response_basis_physical n α j J k)).const_mul (c k))]
  simp_rw [integral_const_mul]
  unfold Matrix.mulVec dotProduct phaseResponseGram phaseMoment
  apply Finset.sum_congr rfl;intro k K;ring

theorem phase_response_gram_cross (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (J : ∀i,InteriorSource (j i)) (i k : ι):
    phaseResponseGram n α j i k= -graphCrossValue (phaseResponseBasis n α j i) (phaseResponseBasis n α j k) := by
  have W:=phase_leading_cross_weak {i} n α j (fun p _=>J p) {k} n α j (fun p _=>J p)
  change graphCrossValue (phaseResponseBasis n α j i) (phaseResponseBasis n α j k)+
    affineSourceValue (phaseFiniteAffineForce {i} n α j) (phaseResponseBasis n α j k)=0 at W
  have E:phaseFiniteAffineForce {i} n α j=phaseTest (n i) (α i) (j i):=by
    funext x;unfold phaseFiniteAffineForce phaseTest;simp only [Finset.sum_singleton]
  rw [E] at W
  change graphCrossValue (phaseResponseBasis n α j i) (phaseResponseBasis n α j k)+phaseResponseGram n α j i k=0 at W
  linarith only [W]

theorem phase_response_gram_symmetry (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (J : ∀i,InteriorSource (j i)) (i k : ι):
    phaseResponseGram n α j i k=phaseResponseGram n α j k i := by
  rw [phase_response_gram_cross n α j J i k,phase_response_gram_cross n α j J k i,graph_cross_symmetric]

theorem phase_scaled_response_source_work (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (J : ∀i,InteriorSource (j i)) (c : ι→ℝ)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    affineSourceValue (phaseFiniteAffineForce Finset.univ n α (fun i t=>c i*j i t)) g=
      dotProduct c (phaseMomentVector n α j g) := by
  have E:(fun x=>phaseFiniteAffineForce Finset.univ n α (fun i t=>c i*j i t) x*measuredGraphHeight g x)=
      fun x=>∑i,c i*(phaseTest (n i) (α i) (j i) x*measuredGraphHeight g x):=by
    funext x;unfold phaseFiniteAffineForce phaseTest;rw [Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i I;ring
  unfold affineSourceValue
  rw [E,integral_finsetSum Finset.univ (fun i _=>(phase_test_height_integrable (n i) (α i) (J i) G).const_mul (c i))]
  simp_rw [integral_const_mul]
  rfl

theorem phase_response_gram_negative (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (J : ∀i,InteriorSource (j i)) (c : ι→ℝ):
    dotProduct c ((phaseResponseGram n α j).mulVec c)= -2*graphQuadValue (phaseScaledResponse n α j c) := by
  have W:=phase_finite_leading_stationary Finset.univ n α (fun i t=>c i*j i t) (fun i _=>interior_source_scale (J i) (c i))
  change 2*graphQuadValue (phaseScaledResponse n α j c)+
    affineSourceValue (phaseFiniteAffineForce Finset.univ n α (fun i t=>c i*j i t)) (phaseScaledResponse n α j c)=0 at W
  rw [phase_scaled_response_source_work n α j J c (phase_scaled_response_physical n α j J c),phase_scaled_response_moments n α j J c] at W
  linarith only [W]

#print axioms phase_scaled_response_moments
#print axioms phase_response_gram_negative
end AdS4CFT3.DiskQES.Angular
