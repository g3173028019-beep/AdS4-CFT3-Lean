import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Self-adjoint diagonal spectral operator
On actual real ℓ²(N) the maximal multiplication operator by any real
sequence lam is densely defined and self-adjoint. Its domain is the set
of x for which lamₙ xₙ is square-summable, derived from the adjoint using
single-coordinate tests. This gives a rigorous spectral realization,
not uniqueness of a differential operator's boundary extension.
-/
namespace AdS4CFT3.DiagonalHamiltonian
open scoped ENNReal Topology LinearPMap
open Filter Set
noncomputable section

abbrev H := lp (fun _ : ℕ => ℝ) 2

def domain (lam : ℕ → ℝ) : Submodule ℝ H where
  carrier := {x | Memℓp (fun n => lam n*x n) 2}
  zero_mem' := by simp; exact zero_mem_ℓp'
  add_mem' {x y} hx hy := by
    change Memℓp (fun n => lam n*x n) 2 at hx
    change Memℓp (fun n => lam n*y n) 2 at hy
    change Memℓp (fun n => lam n*(x+y) n) 2
    have h := hx.add hy
    convert h using 1
    funext n
    simp [mul_add,Pi.add_apply]
  smul_mem' a x hx := by
    change Memℓp (fun n => lam n*x n) 2 at hx
    change Memℓp (fun n => lam n*(a • x) n) 2
    have h := hx.const_mul a
    convert h using 1
    funext n; simp [mul_assoc,mul_left_comm,mul_comm]

def diag (lam : ℕ → ℝ) : H →ₗ.[ℝ] H where
  domain := domain lam
  toFun :=
    { toFun := fun x => ⟨fun n => lam n*x.val n, x.property⟩
      map_add' := by
        intro x y
        ext n
        change lam n*(x.val n+y.val n) = lam n*x.val n+lam n*y.val n
        ring
      map_smul' := by
        intro c x
        ext n
        change lam n*(c*x.val n) = c*(lam n*x.val n)
        ring }

theorem diag_apply (lam : ℕ → ℝ) (x : (diag lam).domain) (n : ℕ) :
    diag lam x n = lam n*x.val n := rfl

theorem mem_diag_domain (lam : ℕ → ℝ) (x : H) :
    x ∈ (diag lam).domain ↔ Memℓp (fun j => lam j*x j) 2 := Iff.rfl

theorem single_mem (lam : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    lp.single 2 n a ∈ (diag lam).domain := by
  rw [mem_diag_domain]
  have he : (fun j => lam j*lp.single (E := fun _ : ℕ => ℝ) 2 n a j) =
      ⇑(lp.single 2 n (lam n*a) : H) := by
    funext j
    by_cases h : j=n
    · subst j; simp
    · simp [lp.single_apply,h,Ne.symm h]
  rw [he]
  exact (lp.single 2 n (lam n*a) : H).memℓp

theorem diag_single (lam : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    diag lam ⟨lp.single 2 n a, single_mem lam n a⟩ = lp.single 2 n (lam n*a) := by
  ext j
  rw [diag_apply]
  by_cases h : j=n
  · subst j; simp
  · simp [lp.single_apply,h,Ne.symm h]

theorem dense_domain (lam : ℕ → ℝ) : Dense ((diag lam).domain : Set H) := by
  intro x
  have hsum := lp.hasSum_single (p := 2) (by norm_num : (2:ℝ≥0∞) ≠ ⊤) x
  apply isClosed_closure.mem_of_tendsto hsum
  filter_upwards [] with s
  apply subset_closure
  apply Submodule.sum_mem
  intro n hn
  exact single_mem lam n (x n)

theorem formal_self_adjoint (lam : ℕ → ℝ) :
    (diag lam).IsFormalAdjoint (diag lam) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext n
  rw [diag_apply,diag_apply]
  simp [Real.inner_apply,mul_assoc,mul_left_comm,mul_comm]

theorem adjoint_coordinate (lam : ℕ → ℝ) (y : (diag lam)†.domain) (n : ℕ) :
    (diag lam)† y n = lam n*y.val n := by
  let x : (diag lam).domain := ⟨lp.single 2 n 1,single_mem lam n 1⟩
  have h := (LinearPMap.adjoint_isFormalAdjoint (dense_domain lam)) y x
  change inner ℝ ((diag lam)† y) (lp.single 2 n 1) =
    inner ℝ y.val (diag lam ⟨lp.single 2 n 1,single_mem lam n 1⟩) at h
  rw [diag_single,lp.inner_single_right,lp.inner_single_right] at h
  simpa [Real.inner_apply,mul_comm] using h

theorem diagonal_isSelfAdjoint (lam : ℕ → ℝ) : IsSelfAdjoint (diag lam) := by
  have h₁ : diag lam ≤ (diag lam)† :=
    (formal_self_adjoint lam).le_adjoint (dense_domain lam)
  have h₂ : (diag lam)† ≤ diag lam := by
    refine ⟨?_,?_⟩
    · intro y hy
      change Memℓp (fun n => lam n*y n) 2
      convert ((diag lam)† ⟨y,hy⟩).memℓp using 1
      funext n
      exact (adjoint_coordinate lam ⟨y,hy⟩ n).symm
    · intro y z hyz
      ext n
      rw [adjoint_coordinate,diag_apply]
      rw [hyz]
  change (diag lam)† = diag lam
  exact le_antisymm h₂ h₁

namespace Generic
variable {ι : Type*} [DecidableEq ι]
variable {𝕜 : Type*} [RCLike 𝕜]

abbrev H := lp (fun _ : ι => 𝕜) 2

def domain (lam : ι → ℝ) : Submodule 𝕜 (H (ι := ι) (𝕜 := 𝕜)) where
  carrier := {x | Memℓp (fun n => (lam n : 𝕜)*x n) 2}
  zero_mem' := by simp; exact zero_mem_ℓp'
  add_mem' {x y} hx hy := by
    change Memℓp (fun n => (lam n : 𝕜)*x n) 2 at hx
    change Memℓp (fun n => (lam n : 𝕜)*y n) 2 at hy
    change Memℓp (fun n => (lam n : 𝕜)*(x+y) n) 2
    have h := hx.add hy
    convert h using 1
    funext n
    simp [mul_add,Pi.add_apply]
  smul_mem' a x hx := by
    change Memℓp (fun n => (lam n : 𝕜)*x n) 2 at hx
    change Memℓp (fun n => (lam n : 𝕜)*(a • x) n) 2
    have h := hx.const_mul a
    convert h using 1
    funext n; simp [mul_assoc,mul_left_comm,mul_comm]

def diag (lam : ι → ℝ) : H (ι := ι) (𝕜 := 𝕜) →ₗ.[𝕜] H (ι := ι) (𝕜 := 𝕜) where
  domain := domain (𝕜 := 𝕜) lam
  toFun :=
    { toFun := fun x => ⟨fun n => (lam n : 𝕜)*x.val n, x.property⟩
      map_add' := by
        intro x y
        ext n
        change (lam n : 𝕜)*(x.val n+y.val n) = (lam n : 𝕜)*x.val n+(lam n : 𝕜)*y.val n
        ring
      map_smul' := by
        intro c x
        ext n
        change (lam n : 𝕜)*(c*x.val n) = c*((lam n : 𝕜)*x.val n)
        ring }

theorem diag_apply (lam : ι → ℝ) (x : (diag (𝕜 := 𝕜) lam).domain) (n : ι) :
    diag (𝕜 := 𝕜) lam x n = (lam n : 𝕜)*x.val n := rfl

theorem mem_diag_domain (lam : ι → ℝ) (x : H (ι := ι) (𝕜 := 𝕜)) :
    x ∈ (diag (𝕜 := 𝕜) lam).domain ↔ Memℓp (fun j => (lam j : 𝕜)*x j) 2 := Iff.rfl

theorem single_mem (lam : ι → ℝ) (n : ι) (a : 𝕜) :
    lp.single 2 n a ∈ (diag (𝕜 := 𝕜) lam).domain := by
  rw [mem_diag_domain]
  have he : (fun j => (lam j : 𝕜)*lp.single (E := fun _ : ι => 𝕜) 2 n a j) =
      ⇑(lp.single 2 n ((lam n : 𝕜)*a) : H (ι := ι) (𝕜 := 𝕜)) := by
    funext j
    by_cases h : j=n
    · subst j; simp
    · simp [lp.single_apply,h,Ne.symm h]
  rw [he]
  exact (lp.single 2 n ((lam n : 𝕜)*a) : H (ι := ι) (𝕜 := 𝕜)).memℓp

theorem diag_single (lam : ι → ℝ) (n : ι) (a : 𝕜) :
    diag (𝕜 := 𝕜) lam ⟨lp.single 2 n a, single_mem (𝕜 := 𝕜) lam n a⟩ = lp.single 2 n ((lam n : 𝕜)*a) := by
  ext j
  rw [diag_apply]
  by_cases h : j=n
  · subst j; simp
  · simp [lp.single_apply,h,Ne.symm h]

theorem dense_domain (lam : ι → ℝ) : Dense ((diag (𝕜 := 𝕜) lam).domain : Set (H (ι := ι) (𝕜 := 𝕜))) := by
  intro x
  have hsum := lp.hasSum_single (p := 2) (by norm_num : (2:ℝ≥0∞) ≠ ⊤) x
  apply isClosed_closure.mem_of_tendsto hsum
  filter_upwards [] with s
  apply subset_closure
  apply Submodule.sum_mem
  intro n hn
  exact single_mem (𝕜 := 𝕜) lam n (x n)

theorem formal_self_adjoint (lam : ι → ℝ) :
    (diag (𝕜 := 𝕜) lam).IsFormalAdjoint (diag (𝕜 := 𝕜) lam) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext n
  rw [diag_apply,diag_apply]
  simp [RCLike.inner_apply,map_mul,RCLike.conj_ofReal,mul_assoc,mul_left_comm,mul_comm]

theorem adjoint_coordinate (lam : ι → ℝ) (y : (diag (𝕜 := 𝕜) lam)†.domain) (n : ι) :
    (diag (𝕜 := 𝕜) lam)† y n = (lam n : 𝕜)*y.val n := by
  let x : (diag (𝕜 := 𝕜) lam).domain := ⟨lp.single 2 n 1,single_mem (𝕜 := 𝕜) lam n 1⟩
  have h := (LinearPMap.adjoint_isFormalAdjoint (dense_domain (𝕜 := 𝕜) lam)) y x
  change inner 𝕜 ((diag (𝕜 := 𝕜) lam)† y) (lp.single 2 n 1) =
    inner 𝕜 y.val (diag (𝕜 := 𝕜) lam ⟨lp.single 2 n 1,single_mem (𝕜 := 𝕜) lam n 1⟩) at h
  rw [diag_single,lp.inner_single_right,lp.inner_single_right] at h
  have hc := congrArg (star : 𝕜 → 𝕜) h
  simpa [RCLike.inner_apply,map_mul,RCLike.conj_ofReal,mul_comm] using hc

theorem diagonal_isSelfAdjoint (lam : ι → ℝ) : IsSelfAdjoint (diag (𝕜 := 𝕜) lam) := by
  have h₁ : diag (𝕜 := 𝕜) lam ≤ (diag (𝕜 := 𝕜) lam)† :=
    (formal_self_adjoint (𝕜 := 𝕜) lam).le_adjoint (dense_domain (𝕜 := 𝕜) lam)
  have h₂ : (diag (𝕜 := 𝕜) lam)† ≤ diag (𝕜 := 𝕜) lam := by
    refine ⟨?_,?_⟩
    · intro y hy
      change Memℓp (fun n => (lam n : 𝕜)*y n) 2
      convert ((diag (𝕜 := 𝕜) lam)† ⟨y,hy⟩).memℓp using 1
      funext n
      exact (adjoint_coordinate (𝕜 := 𝕜) lam ⟨y,hy⟩ n).symm
    · intro y z hyz
      ext n
      rw [adjoint_coordinate,diag_apply]
      rw [hyz]
  change (diag (𝕜 := 𝕜) lam)† = diag lam
  exact le_antisymm h₂ h₁

end Generic

end
end AdS4CFT3.DiagonalHamiltonian
#print axioms AdS4CFT3.DiagonalHamiltonian.diagonal_isSelfAdjoint

#print axioms AdS4CFT3.DiagonalHamiltonian.Generic.diagonal_isSelfAdjoint
