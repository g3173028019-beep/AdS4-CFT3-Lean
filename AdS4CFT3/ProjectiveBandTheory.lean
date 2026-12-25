import AdS4CFT3.ProjectiveSectionBasis
import AdS4CFT3.HilbertResolvent
/-! Common Hilbert realizations of invariant differentials diagonal in CPⁿ
harmonic blocks. This interface is independent of the brane potential,
charge, spectrum, sign convention and the existence of nonempty blocks. -/
noncomputable section
namespace AdS4CFT3.ProjectiveBandTheory
open ProjectiveSectionBasis HilbertDiagonal HilbertResolvent Filter
open scoped ENNReal Topology LinearPMap
variable (n N:ℕ) (band:ℕ→ℝ)
def eigenvalue (i:Index n N):ℝ:=band i.1
def positiveLaplacian : Space n N →ₗ.[ℂ] Space n N := operator (basis n N) ((eigenvalue n N band))

theorem dense_domain : Dense (((positiveLaplacian n N band)).domain : Set (Space n N)) :=
  dense_operator_domain (basis n N) ((eigenvalue n N band))

theorem selfAdjoint : IsSelfAdjoint ((positiveLaplacian n N band)) := operator_selfAdjoint (basis n N) ((eigenvalue n N band))

/-- Maximal spectral domain: precisely the squared-(eigenvalue n N band) weighted summability. -/
theorem domain_iff (u : Space n N) : u ∈ ((positiveLaplacian n N band)).domain ↔
    Memℓp (fun i : Index n N => ((eigenvalue n N band) i : ℂ)*(basis n N).repr u i) 2 := Iff.rfl

def eigenspace (z : ℂ) : Submodule ℂ (Space n N) :=
  (LinearMap.ker (((positiveLaplacian n N band)).toFun - z • ((positiveLaplacian n N band)).domain.subtype)).map
    ((positiveLaplacian n N band)).domain.subtype

theorem mem_eigenspace (z : ℂ) (u : Space n N) : u ∈ (eigenspace n N band) z ↔
    ∃ hu : u ∈ ((positiveLaplacian n N band)).domain, (positiveLaplacian n N band) ⟨u,hu⟩=z • u := by
  constructor
  · rintro ⟨⟨x,hx⟩,h,he⟩; change x=u at he;subst u;exact ⟨hx,sub_eq_zero.mp h⟩
  · rintro ⟨hu,h⟩;exact ⟨⟨u,hu⟩,sub_eq_zero.mpr h,rfl⟩

theorem coeff_off_level {d : ℕ} {u : Space n N} (hu : u ∈ level n N d) (i : Index n N) (hi : i.1≠d) :
    (basis n N).repr u i=0 := by
  rw [(basis n N).repr_apply_apply]
  obtain ⟨q,hq⟩ := basis_mode n N i
  rw [←hq];exact orth n hi ⟨q,rfl⟩ hu

theorem level_eigen {d : ℕ} {u : Space n N} (hu : u ∈ level n N d) : u ∈ (eigenspace n N band) (band d) := by
  let B := basis n N
  have hx (i : Index n N) : ((eigenvalue n N band) i : ℂ)*B.repr u i = (band d:ℂ)*B.repr u i := by
    by_cases h : i.1=d
    · simp [eigenvalue,h]
    · rw [show B.repr u i=0 from (coeff_off_level n N) hu i h,mul_zero,mul_zero]
  have hdom : u ∈ ((positiveLaplacian n N band)).domain := by
    rw [(domain_iff n N band)]; simp only [←show B=basis n N from rfl,hx]
    exact (B.repr u).memℓp.const_mul (band d:ℂ)
  refine ((mem_eigenspace n N band) _ _).mpr ⟨hdom,B.repr.injective ?_⟩
  ext i;rw [map_smul];change B.repr (operator B ((eigenvalue n N band)) ⟨u,hdom⟩) i = _
  rw [repr_operator];exact hx i

theorem coeff_eigen {z : ℂ} {u : Space n N} (hu : u ∈ (eigenspace n N band) z) (i : Index n N) :
    ((eigenvalue n N band) i : ℂ)*(basis n N).repr u i = z*(basis n N).repr u i := by
  obtain ⟨hx,hh⟩ := ((mem_eigenspace n N band) z u).mp hu
  let x : (operator (basis n N) ((eigenvalue n N band))).domain := ⟨u,hx⟩
  have heq : operator (basis n N) ((eigenvalue n N band)) x = z • u := hh
  have h := repr_operator (basis n N) ((eigenvalue n N band)) x i
  rw [heq,map_smul] at h
  exact h.symm

theorem eigen_level (hb:Function.Injective band) {d : ℕ} {u : Space n N} (hu : u ∈ (eigenspace n N band) (band d)) : u ∈ level n N d := by
  let B := basis n N
  have hx (i : Index n N) (hi : i.1≠d) : B.repr u i = 0 := by
    have h := (coeff_eigen n N band) hu i
    have hm : (((eigenvalue n N band) i : ℂ)-(band d:ℂ))*B.repr u i=0 := by dsimp [B];linear_combination h
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hb.ne hi))
  apply (level n N d).isClosed_of_finiteDimensional.mem_of_tendsto (B.hasSum_repr u)
  filter_upwards [] with s
  apply Submodule.sum_mem;intro i _
  by_cases hi : i.1=d
  · apply Submodule.smul_mem;obtain ⟨p,hp⟩ := basis_mode n N i
    rw [←show basis n N i = B i from rfl,←hp,←hi];exact ⟨p,rfl⟩
  · rw [hx i hi,zero_smul];exact (level n N d).zero_mem

theorem exact_eigenspace (hb:Function.Injective band) (d : ℕ) : (eigenspace n N band) (band d) = level n N d :=
  le_antisymm (fun _ => (eigen_level n N band) hb) (fun _ => (level_eigen n N band))

theorem exact_multiplicity (hb:Function.Injective band) (d : ℕ) : Module.finrank ℂ ((eigenspace n N band) (band d)) =
    mult n N d := by rw [(exact_eigenspace n N band) hb,level_dim]


def cutoff (m:ℕ):Finset (Index n N):=(Finset.range m).sigma (fun j=>(Finset.univ:Finset (Fin (mult n N j))))
theorem escapes (hb:Tendsto band atTop atTop):Escapes ((eigenvalue n N band)):=by
  intro a;obtain ⟨m,M⟩:=Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hb) a)
  refine ⟨cutoff n N m,?_⟩;intro i hi;apply M
  simpa [cutoff] using hi
theorem misses (nonempty:∀j,0<mult n N j) (z:ℂ):(¬∃j:ℕ,z=(band j:ℂ))↔∀i:Index n N,((eigenvalue n N band) i:ℂ)≠z:=by
  constructor
  · intro h i e;exact h ⟨i.1,e.symm⟩
  · rintro h ⟨j,e⟩;exact h ⟨j,⟨0,nonempty j⟩⟩ e.symm
theorem spectrum_exact (hb:Tendsto band atTop atTop) (hn:∀j,0<mult n N j) (z:ℂ):
    ¬Regular (positiveLaplacian n N band) z↔∃j:ℕ,z=(band j:ℂ):=by
  rw [positiveLaplacian,regular_iff _ _ _ ((escapes n N band) hb)];exact (not_congr ((misses n N band) hn z).symm).trans not_not
theorem compact_inverse (hb:Tendsto band atTop atTop) (hn:∀j,0<mult n N j)
    (z:ℂ) (hz:¬∃j:ℕ,z=(band j:ℂ)):
    ∃R:Space n N→L[ℂ]Space n N,Resolves (positiveLaplacian n N band) z R ∧ IsCompactOperator R:=
  compact_resolvent _ _ _ ((escapes n N band) hb) (((misses n N band) hn z).mp hz)
end AdS4CFT3.ProjectiveBandTheory
#print axioms AdS4CFT3.ProjectiveBandTheory.exact_eigenspace
#print axioms AdS4CFT3.ProjectiveBandTheory.spectrum_exact
#print axioms AdS4CFT3.ProjectiveBandTheory.compact_inverse
