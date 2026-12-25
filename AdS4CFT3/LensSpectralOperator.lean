import AdS4CFT3.LensGap
import AdS4CFT3.HilbertDiagonal

/-! The positive scalar angular Laplacian realized as an actual densely
defined self-adjoint operator. Its whole eigenspace at each allowed degree is
exactly the previously counted finite-dimensional geometric block, not just
a lower bound. The identity with differential operators proved here is on
the polynomial tower; uniqueness of an unrelated chart-domain extension is
not asserted. -/
noncomputable section
namespace AdS4CFT3.LensSpectralOperator
open MeasureTheory Gravity ABJM LensAngularBasis LensOrthogonality HilbertDiagonal
open scoped ENNReal Topology LinearPMap
variable (k : ℕ) [NeZero k]

def eigenvalue (i : Index k) : ℝ := angularEigenvalue i.1

def positiveLaplacian : H k →ₗ.[ℂ] H k := operator (harmonicBasis k) (eigenvalue k)

theorem dense_domain : Dense ((positiveLaplacian k).domain : Set (H k)) :=
  dense_operator_domain (harmonicBasis k) (eigenvalue k)

theorem selfAdjoint : IsSelfAdjoint (positiveLaplacian k) := operator_selfAdjoint (harmonicBasis k) (eigenvalue k)

/-- Maximal spectral domain: precisely the squared-eigenvalue weighted summability. -/
theorem domain_iff (u : H k) : u ∈ (positiveLaplacian k).domain ↔
    Memℓp (fun i : Index k => (eigenvalue k i : ℂ)*(harmonicBasis k).repr u i) 2 := Iff.rfl

def eigenspace (z : ℂ) : Submodule ℂ (H k) :=
  (LinearMap.ker ((positiveLaplacian k).toFun - z • (positiveLaplacian k).domain.subtype)).map
    (positiveLaplacian k).domain.subtype

theorem mem_eigenspace (z : ℂ) (u : H k) : u ∈ eigenspace k z ↔
    ∃ hu : u ∈ (positiveLaplacian k).domain, positiveLaplacian k ⟨u,hu⟩=z • u := by
  constructor
  · rintro ⟨⟨x,hx⟩,h,he⟩; change x=u at he;subst u;exact ⟨hx,sub_eq_zero.mp h⟩
  · rintro ⟨hu,h⟩;exact ⟨⟨u,hu⟩,sub_eq_zero.mpr h,rfl⟩

theorem coeff_off_level {d : ℕ} {u : H k} (hu : u ∈ level k d) (i : Index k) (hi : i.1≠d) :
    (harmonicBasis k).repr u i=0 := by
  rw [(harmonicBasis k).repr_apply_apply]
  obtain ⟨q,hq⟩ := basis_is_mode k i
  rw [←hq];exact level_orthogonal k i.1 d hi ⟨q,rfl⟩ hu

theorem level_eigen {d : ℕ} {u : H k} (hu : u ∈ level k d) : u ∈ eigenspace k (angularEigenvalue d) := by
  let B := harmonicBasis k
  have hx (i : Index k) : (eigenvalue k i : ℂ)*B.repr u i = (angularEigenvalue d:ℂ)*B.repr u i := by
    by_cases h : i.1=d
    · simp [eigenvalue,h]
    · rw [show B.repr u i=0 from coeff_off_level k hu i h,mul_zero,mul_zero]
  have hdom : u ∈ (positiveLaplacian k).domain := by
    rw [domain_iff]; simp only [←show B=harmonicBasis k from rfl,hx]
    exact (B.repr u).memℓp.const_mul (angularEigenvalue d:ℂ)
  refine (mem_eigenspace k _ _).mpr ⟨hdom,B.repr.injective ?_⟩
  ext i;rw [map_smul];change B.repr (operator B (eigenvalue k) ⟨u,hdom⟩) i = _
  rw [repr_operator];exact hx i

theorem coeff_eigen {z : ℂ} {u : H k} (hu : u ∈ eigenspace k z) (i : Index k) :
    (eigenvalue k i : ℂ)*(harmonicBasis k).repr u i = z*(harmonicBasis k).repr u i := by
  obtain ⟨hx,hh⟩ := (mem_eigenspace k z u).mp hu
  let x : (operator (harmonicBasis k) (eigenvalue k)).domain := ⟨u,hx⟩
  have heq : operator (harmonicBasis k) (eigenvalue k) x = z • u := hh
  have h := repr_operator (harmonicBasis k) (eigenvalue k) x i
  rw [heq,map_smul] at h
  exact h.symm

theorem eigen_level {d : ℕ} {u : H k} (hu : u ∈ eigenspace k (angularEigenvalue d)) : u ∈ level k d := by
  let B := harmonicBasis k
  have hx (i : Index k) (hi : i.1≠d) : B.repr u i = 0 := by
    have h := coeff_eigen k hu i
    have hm : ((eigenvalue k i : ℂ)-(angularEigenvalue d:ℂ))*B.repr u i=0 := by dsimp [B];linear_combination h
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (by exact_mod_cast eigenvalue_strictMono.injective.ne hi))
  apply (level k d).isClosed_of_finiteDimensional.mem_of_tendsto (B.hasSum_repr u)
  filter_upwards [] with s
  apply Submodule.sum_mem;intro i _
  by_cases hi : i.1=d
  · apply Submodule.smul_mem;obtain ⟨p,hp⟩ := basis_is_mode k i
    rw [←show harmonicBasis k i = B i from rfl,←hp,←hi];exact ⟨p,rfl⟩
  · rw [hx i hi,zero_smul];exact (level k d).zero_mem

theorem exact_eigenspace (d : ℕ) : eigenspace k (angularEigenvalue d) = level k d :=
  le_antisymm (fun _ => eigen_level k) (fun _ => level_eigen k)

theorem exact_multiplicity (d : ℕ) : Module.finrank ℂ (eigenspace k (angularEigenvalue d)) =
    LensAngularBasis.multiplicity k d := by rw [exact_eigenspace,level_dim]

/-- No further point eigenvalue, real or complex, occurs. -/
theorem point_eigenvalues (z : ℂ) : (∃ u : H k,u≠0 ∧ u ∈ eigenspace k z) ↔
    ∃ d : ℕ, 0<LensAngularBasis.multiplicity k d ∧ z=(angularEigenvalue d:ℂ) := by
  constructor
  · rintro ⟨u,hu,he⟩
    have hn : ∃ i, (harmonicBasis k).repr u i≠0 := by
      by_contra! hn;apply hu;apply (harmonicBasis k).repr.injective;ext i;simp [hn]
    obtain ⟨i,hi⟩ := hn
    exact ⟨i.1,Nat.zero_lt_of_lt i.2.isLt,(mul_right_cancel₀ hi (coeff_eigen k he i)).symm⟩
  · rintro ⟨d,hd,rfl⟩;let i : Index k := ⟨d,⟨0,hd⟩⟩
    refine ⟨harmonicBasis k i,(harmonicBasis k).orthonormal.ne_zero i,?_⟩
    apply (mem_eigenspace k _ _).2
    exact ⟨vector_mem (harmonicBasis k) (eigenvalue k) i,vector_eigen (harmonicBasis k) (eigenvalue k) i⟩

end AdS4CFT3.LensSpectralOperator
#print axioms AdS4CFT3.LensSpectralOperator.selfAdjoint
#print axioms AdS4CFT3.LensSpectralOperator.point_eigenvalues
