import AdS4CFT3.DiskQESAngularActualPhaseFeedbackCubicEntropy

/-!
# Explicit finite-rank third bulk shape derivative

A specified smooth-state third shape derivative may couple
three independent Fourier test moments. A real symmetric
finite tensor of coefficients gives its honest trilinear
functional on the measured disk. Differentiating with
respect to one shape factor yields a genuine finite compact-
interior Fourier force. This is an explicit state input:
no claim is made that an arbitrary QFT state has such a
finite-rank or smooth third derivative.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

structure SymmetricThirdKernel (s : Finset ι) (T : ι→ι→ι→ℝ) : Prop where
  swap12 : ∀i∈s,∀j∈s,∀k∈s,T i j k=T j i k
  swap23 : ∀i∈s,∀j∈s,∀k∈s,T i j k=T i k j

def phaseThirdPair (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    (T : ι→ι→ι→ℝ) (h g l : ℝ→ℝ→ℝ) :=
  ∑i∈s,∑j∈s,∑k∈s,T i j k*phaseMoment (n i) (α i) (f i) h*
    phaseMoment (n j) (α j) (f j) g*phaseMoment (n k) (α k) (f k) l

def phaseThirdCoeff (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    (T : ι→ι→ι→ℝ) (h g : ℝ→ℝ→ℝ) (i : ι) :=
  ∑j∈s,∑k∈s,T i j k*phaseMoment (n j) (α j) (f j) h*
    phaseMoment (n k) (α k) (f k) g

def phaseThirdForce (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    (T : ι→ι→ι→ℝ) (h g : ℝ→ℝ→ℝ) :=
  phaseFiniteAffineForce s n α (fun i t=>phaseThirdCoeff s n α f T h g i*f i t)

theorem phase_third_pair_swap12 (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    {T : ι→ι→ι→ℝ} (S : SymmetricThirdKernel s T) (h g l : ℝ→ℝ→ℝ):
    phaseThirdPair s n α f T h g l=phaseThirdPair s n α f T g h l := by
  unfold phaseThirdPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i I
  apply Finset.sum_congr rfl;intro j J
  apply Finset.sum_congr rfl;intro k K
  rw [S.swap12 j J i I k K];ring

theorem phase_third_pair_swap23 (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    {T : ι→ι→ι→ℝ} (S : SymmetricThirdKernel s T) (h g l : ℝ→ℝ→ℝ):
    phaseThirdPair s n α f T h g l=phaseThirdPair s n α f T h l g := by
  unfold phaseThirdPair
  apply Finset.sum_congr rfl;intro i I
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j J
  apply Finset.sum_congr rfl;intro k K
  rw [S.swap23 i I k K j J];ring

theorem phase_third_force_source (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    (T : ι→ι→ι→ℝ) (h g : ℝ→ℝ→ℝ) (J : ∀i∈s,InteriorSource (f i)):
    ∀i∈s,InteriorSource (fun t=>phaseThirdCoeff s n α f T h g i*f i t) := by
  intro i I
  refine ⟨(J i I).continuous.const_mul _,?_⟩
  apply Set.Subset.trans ?_ (J i I).support
  apply closure_mono
  intro t X
  change phaseThirdCoeff s n α f T h g i*f i t≠0 at X
  exact fun E=>X (by rw [E,mul_zero])

theorem phase_third_force_actual_pair (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (f : ι→ℝ→ℝ)
    (T : ι→ι→ι→ℝ) (J : ∀i∈s,InteriorSource (f i)) (h g : ℝ→ℝ→ℝ)
    {l : ℝ→ℝ→ℝ} (L : PhysicalFiniteGraph l):
    affineSourceValue (phaseThirdForce s n α f T h g) l=phaseThirdPair s n α f T l h g := by
  let c:=phaseThirdCoeff s n α f T h g
  let F:=fun i x=>phaseTest (n i) (α i) (f i) x*measuredGraphHeight l x
  have E:(fun x=>phaseThirdForce s n α f T h g x*measuredGraphHeight l x)=
      fun x=>∑i∈s,c i*F i x:=by
    funext x;unfold phaseThirdForce phaseFiniteAffineForce
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i I
    unfold c F phaseTest;ring
  unfold affineSourceValue
  rw [E,integral_finsetSum s (fun i I=>(phase_test_height_integrable (n i) (α i) (J i I) L).const_mul (c i))]
  simp_rw [integral_const_mul]
  unfold phaseThirdPair
  apply Finset.sum_congr rfl;intro i I
  change c i*phaseMoment (n i) (α i) (f i) l=_
  unfold c phaseThirdCoeff
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro j J0
  apply Finset.sum_congr rfl;intro k K;ring

#print axioms phase_third_force_source
#print axioms phase_third_pair_swap12
#print axioms phase_third_pair_swap23
#print axioms phase_third_force_actual_pair
end AdS4CFT3.DiskQES.Angular
