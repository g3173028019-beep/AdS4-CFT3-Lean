import AdS4CFT3.DiskQESAngularActualPhaseFiniteCorrection

/-!
# Genuine finite-rank nonradial bulk entropy Hessian on the physical disk

A finite-rank prescribed bulk shape Hessian is represented
by real symmetric coefficients M_ij and compact-interior
radial Fourier test functions with independent phases.
Its kernel action on a physical graph uses actual measured
shape moments over the full disk, not isolated harmonic
amplitudes. Each output is a finite physical entropy force,
including off-diagonal angular-mode coupling. The resulting
quadratic entropy functional has its exact affine plus
Hessian first variation. This is an explicit finite-rank
model of the bulk-state entropy Hessian, not a derivation
of that Hessian for an unspecified quantum state.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

local instance hessianDiskFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

def phaseTest (n : ℕ) (α : ℝ) (j : ℝ→ℝ) (x : ℝ×ℝ) :=
  j x.1*cos ((n:ℝ)*x.2+α)
def phaseMoment (n : ℕ) (α : ℝ) (j : ℝ→ℝ) (h : ℝ→ℝ→ℝ) :=
  ∫x,phaseTest n α j x*measuredGraphHeight h x ∂diskMeasure

theorem phase_test_height_integrable (n : ℕ) (α : ℝ) {j : ℝ→ℝ} (J : InteriorSource j)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    Integrable (fun x=>phaseTest n α j x*measuredGraphHeight h x) diskMeasure := by
  obtain ⟨D,HD⟩:=isCompact_Icc.exists_bound_of_continuousOn (J.continuous.continuousOn (s:=Icc (0:ℝ) 1))
  obtain ⟨C,C0,HC⟩:=H.uvCubic
  have M:Measurable (phaseTest n α j):=by
    unfold phaseTest
    exact (J.continuous.measurable.comp measurable_fst).mul
      (measurable_cos.comp ((measurable_const.mul measurable_snd).add measurable_const))
  apply (integrable_const (|D| * C)).mono' (M.mul H.measuredHeight).aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  have T:=Ioo_subset_Icc_self X
  have A:‖j x.1‖≤|D|:=(HD _ T).trans (le_abs_self _)
  have B:‖cos ((n:ℝ)*x.2+α)‖≤1:=by rw [Real.norm_eq_abs];exact abs_cos_le_one _
  have E:‖measuredGraphHeight h x‖≤C:=by
    rw [Real.norm_eq_abs];exact (HC x.1 T x.2).trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ T.1 T.2 : x.1^3≤1) C0).trans_eq (mul_one _))
  unfold phaseTest
  change ‖(j x.1*cos ((n:ℝ)*x.2+α))*measuredGraphHeight h x‖≤|D| * C
  rw [norm_mul,norm_mul]
  have Q:‖j x.1‖*‖cos ((n:ℝ)*x.2+α)‖≤|D|:=
    (mul_le_mul A B (norm_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)
  exact mul_le_mul Q E (norm_nonneg _) (abs_nonneg _)

def phaseHessianCoeff (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (h : ℝ→ℝ→ℝ) (i : ι) :=
  ∑k∈s,M i k*phaseMoment (n k) (α k) (j k) h

def phaseHessianForce (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (h : ℝ→ℝ→ℝ) :=
  phaseFiniteAffineForce s n α (fun i t=>phaseHessianCoeff s n α j M h i*j i t)

def phaseHessianPair (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (h g : ℝ→ℝ→ℝ) :=
  ∑i∈s,∑k∈s,M i k*phaseMoment (n i) (α i) (j i) h*phaseMoment (n k) (α k) (j k) g

theorem phase_hessian_force_source (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (h : ℝ→ℝ→ℝ) (J : ∀i∈s,InteriorSource (j i)):
    ∀i∈s,InteriorSource (fun t=>phaseHessianCoeff s n α j M h i*j i t) := by
  intro i I
  refine ⟨(J i I).continuous.const_mul _,?_⟩
  apply Set.Subset.trans ?_ (J i I).support
  apply closure_mono
  intro t T
  change phaseHessianCoeff s n α j M h i*j i t≠0 at T
  exact fun E=>T (by rw [E,mul_zero])

theorem phase_hessian_pair_symmetric (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (S : ∀i∈s,∀k∈s,M i k=M k i) (h g : ℝ→ℝ→ℝ):
    phaseHessianPair s n α j M h g=phaseHessianPair s n α j M g h := by
  unfold phaseHessianPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro k K
  apply Finset.sum_congr rfl;intro i I
  rw [S i I k K];ring

theorem phase_hessian_pair_actual_source (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (J : ∀i∈s,InteriorSource (j i)) (h : ℝ→ℝ→ℝ)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    affineSourceValue (phaseHessianForce s n α j M h) g=phaseHessianPair s n α j M g h := by
  let c:=phaseHessianCoeff s n α j M h
  let F:=fun i x=>phaseTest (n i) (α i) (j i) x*measuredGraphHeight g x
  have E:(fun x=>phaseHessianForce s n α j M h x*measuredGraphHeight g x)=
      fun x=>∑i∈s,c i*F i x:=by
    funext x;unfold phaseHessianForce phaseFiniteAffineForce
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i I
    unfold c F phaseTest;ring
  unfold affineSourceValue
  rw [E,integral_finsetSum s (fun i I=>(phase_test_height_integrable (n i) (α i) (J i I) G).const_mul (c i))]
  simp_rw [integral_const_mul]
  unfold phaseHessianPair
  apply Finset.sum_congr rfl;intro i I
  change c i*phaseMoment (n i) (α i) (j i) g=_
  unfold c phaseHessianCoeff;rw [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro k K;ring

#print axioms phase_hessian_force_source
#print axioms phase_hessian_pair_actual_source
#print axioms phase_hessian_pair_symmetric
end AdS4CFT3.DiskQES.Angular
