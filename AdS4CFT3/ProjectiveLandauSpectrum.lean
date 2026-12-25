import AdS4CFT3.ProjectiveLandauBasis
import AdS4CFT3.HilbertResolvent
/-! Self-adjoint magnetic Landau Hamiltonian in Fubini–Study Laplacian
units, exact eigenspaces, full spectrum and compact resolvent. -/
noncomputable section
set_option maxHeartbeats 1300000
namespace AdS4CFT3.ProjectiveLandauSpectrum
open ProjectiveLandauBasis HilbertDiagonal HilbertResolvent
open scoped ENNReal Topology LinearPMap
variable (k:ℕ)
def band (N j:ℕ):ℝ:=6*N+4*j*(j+N+3)
theorem band_strict (N:ℕ):StrictMono (band N):=by
  apply strictMono_nat_of_lt_succ;intro j;unfold band;push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) N]
def eigenvalue (i:Index k):ℝ:=band k i.1
def positiveLaplacian : Space k →ₗ.[ℂ] Space k := operator (basis k) (eigenvalue k)

theorem dense_domain : Dense ((positiveLaplacian k).domain : Set (Space k)) :=
  dense_operator_domain (basis k) (eigenvalue k)

theorem selfAdjoint : IsSelfAdjoint (positiveLaplacian k) := operator_selfAdjoint (basis k) (eigenvalue k)

/-- Maximal spectral domain: precisely the squared-eigenvalue weighted summability. -/
theorem domain_iff (u : Space k) : u ∈ (positiveLaplacian k).domain ↔
    Memℓp (fun i : Index k => (eigenvalue k i : ℂ)*(basis k).repr u i) 2 := Iff.rfl

def eigenspace (z : ℂ) : Submodule ℂ (Space k) :=
  (LinearMap.ker ((positiveLaplacian k).toFun - z • (positiveLaplacian k).domain.subtype)).map
    (positiveLaplacian k).domain.subtype

theorem mem_eigenspace (z : ℂ) (u : Space k) : u ∈ eigenspace k z ↔
    ∃ hu : u ∈ (positiveLaplacian k).domain, positiveLaplacian k ⟨u,hu⟩=z • u := by
  constructor
  · rintro ⟨⟨x,hx⟩,h,he⟩; change x=u at he;subst u;exact ⟨hx,sub_eq_zero.mp h⟩
  · rintro ⟨hu,h⟩;exact ⟨⟨u,hu⟩,sub_eq_zero.mpr h,rfl⟩

theorem coeff_off_level {d : ℕ} {u : Space k} (hu : u ∈ level k d) (i : Index k) (hi : i.1≠d) :
    (basis k).repr u i=0 := by
  rw [(basis k).repr_apply_apply]
  obtain ⟨q,hq⟩ := basis_mode k i
  rw [←hq];exact orth hi ⟨q,rfl⟩ hu

theorem level_eigen {d : ℕ} {u : Space k} (hu : u ∈ level k d) : u ∈ eigenspace k (band k d) := by
  let B := basis k
  have hx (i : Index k) : (eigenvalue k i : ℂ)*B.repr u i = (band k d:ℂ)*B.repr u i := by
    by_cases h : i.1=d
    · simp [eigenvalue,h]
    · rw [show B.repr u i=0 from coeff_off_level k hu i h,mul_zero,mul_zero]
  have hdom : u ∈ (positiveLaplacian k).domain := by
    rw [domain_iff]; simp only [←show B=basis k from rfl,hx]
    exact (B.repr u).memℓp.const_mul (band k d:ℂ)
  refine (mem_eigenspace k _ _).mpr ⟨hdom,B.repr.injective ?_⟩
  ext i;rw [map_smul];change B.repr (operator B (eigenvalue k) ⟨u,hdom⟩) i = _
  rw [repr_operator];exact hx i

theorem coeff_eigen {z : ℂ} {u : Space k} (hu : u ∈ eigenspace k z) (i : Index k) :
    (eigenvalue k i : ℂ)*(basis k).repr u i = z*(basis k).repr u i := by
  obtain ⟨hx,hh⟩ := (mem_eigenspace k z u).mp hu
  let x : (operator (basis k) (eigenvalue k)).domain := ⟨u,hx⟩
  have heq : operator (basis k) (eigenvalue k) x = z • u := hh
  have h := repr_operator (basis k) (eigenvalue k) x i
  rw [heq,map_smul] at h
  exact h.symm

theorem eigen_level {d : ℕ} {u : Space k} (hu : u ∈ eigenspace k (band k d)) : u ∈ level k d := by
  let B := basis k
  have hx (i : Index k) (hi : i.1≠d) : B.repr u i = 0 := by
    have h := coeff_eigen k hu i
    have hm : ((eigenvalue k i : ℂ)-(band k d:ℂ))*B.repr u i=0 := by dsimp [B];linear_combination h
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (by exact_mod_cast (band_strict k).injective.ne hi))
  apply (level k d).isClosed_of_finiteDimensional.mem_of_tendsto (B.hasSum_repr u)
  filter_upwards [] with s
  apply Submodule.sum_mem;intro i _
  by_cases hi : i.1=d
  · apply Submodule.smul_mem;obtain ⟨p,hp⟩ := basis_mode k i
    rw [←show basis k i = B i from rfl,←hp,←hi];exact ⟨p,rfl⟩
  · rw [hx i hi,zero_smul];exact (level k d).zero_mem

theorem exact_eigenspace (d : ℕ) : eigenspace k (band k d) = level k d :=
  le_antisymm (fun _ => eigen_level k) (fun _ => level_eigen k)

theorem exact_multiplicity (d : ℕ) : Module.finrank ℂ (eigenspace k (band k d)) =
    mult k d := by rw [exact_eigenspace,level_dim]


def cutoff (m:ℕ):Finset (Index k):=(Finset.range m).sigma (fun j=>(Finset.univ:Finset (Fin (mult k j))))
theorem escapes:Escapes (eigenvalue k):=by
  intro a;obtain ⟨m,hm⟩:=exists_nat_gt a;refine ⟨cutoff k m,?_⟩;intro i hi
  have hx : m  ≤  i.1:=by simpa [cutoff] using hi
  have hc:(m:ℝ) ≤ i.1:=by exact_mod_cast hx
  change a ≤ 6*(k:ℝ)+4*i.1*(i.1+k+3)
  nlinarith [sq_nonneg (i.1:ℝ),Nat.cast_nonneg (α:=ℝ) k, Nat.cast_nonneg (α:=ℝ) i.1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.1) (Nat.cast_nonneg (α:=ℝ) k)]
theorem misses (z:ℂ):(¬∃j:ℕ,z=(band k j:ℂ))↔∀i:Index k,(eigenvalue k i:ℂ)≠z:=by
  constructor
  · intro h i e;exact h ⟨i.1,e.symm⟩
  · rintro h ⟨j,e⟩;exact h ⟨j,⟨0,mult_pos k j⟩⟩ e.symm
theorem spectrum_exact (z:ℂ):¬Regular (positiveLaplacian k) z↔∃j:ℕ,z=(band k j:ℂ):=by
  rw [positiveLaplacian,regular_iff _ _ _ (escapes k)];exact (not_congr (misses k z).symm).trans not_not
theorem compact_inverse (z:ℂ) (hz:¬∃j:ℕ,z=(band k j:ℂ)):
    ∃R:Space k→L[ℂ]Space k,Resolves (positiveLaplacian k) z R ∧ IsCompactOperator R:=
  compact_resolvent _ _ _ (escapes k) ((misses k z).mp hz)
theorem lowest (j:ℕ):6*(k:ℝ) ≤ band k j ∧ (band k j=6*(k:ℝ)↔j=0):=by
  have h:band k 0=6*(k:ℝ):=by simp [band]
  rw [←h];exact ⟨(band_strict k).monotone (Nat.zero_le _),(band_strict k).injective.eq_iff⟩
theorem first_gap:band k 1-band k 0=4*(k+4):=by unfold band;push_cast;ring
end AdS4CFT3.ProjectiveLandauSpectrum
#print axioms AdS4CFT3.ProjectiveLandauSpectrum.exact_eigenspace
#print axioms AdS4CFT3.ProjectiveLandauSpectrum.spectrum_exact
#print axioms AdS4CFT3.ProjectiveLandauSpectrum.compact_inverse
