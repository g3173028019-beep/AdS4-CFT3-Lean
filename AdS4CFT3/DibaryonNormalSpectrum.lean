import AdS4CFT3.ProjectiveSectionBasis
import AdS4CFT3.DibaryonNormalDynamics
import AdS4CFT3.HilbertResolvent
/-! The D4 spatial normal Jacobi realization on the *entire* L² charge-1
sector of S⁵. The zero eigenspace is physical: it is not divided out.
All frequencies and finite multiplicities concern the linearized probe. -/
noncomputable section
namespace AdS4CFT3.DibaryonNormalSpectrum
open ProjectiveSectionBasis HilbertDiagonal HilbertResolvent
open scoped ENNReal Topology LinearPMap
def band (j:ℕ):ℝ:=4*j*(j+3)
theorem band_strict:StrictMono band:=by
  apply strictMono_nat_of_lt_succ;intro j;unfold band;push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) j]
def eigenvalue (i:Index 2 1):ℝ:=band i.1
def positiveLaplacian : Space 2 1 →ₗ.[ℂ] Space 2 1 := operator (basis 2 1) (eigenvalue)

theorem dense_domain : Dense ((positiveLaplacian).domain : Set (Space 2 1)) :=
  dense_operator_domain (basis 2 1) (eigenvalue)

theorem selfAdjoint : IsSelfAdjoint (positiveLaplacian) := operator_selfAdjoint (basis 2 1) (eigenvalue)

/-- Maximal spectral domain: precisely the squared-eigenvalue weighted summability. -/
theorem domain_iff (u : Space 2 1) : u ∈ (positiveLaplacian).domain ↔
    Memℓp (fun i : Index 2 1 => (eigenvalue i : ℂ)*(basis 2 1).repr u i) 2 := Iff.rfl

def eigenspace (z : ℂ) : Submodule ℂ (Space 2 1) :=
  (LinearMap.ker ((positiveLaplacian).toFun - z • (positiveLaplacian).domain.subtype)).map
    (positiveLaplacian).domain.subtype

theorem mem_eigenspace (z : ℂ) (u : Space 2 1) : u ∈ eigenspace z ↔
    ∃ hu : u ∈ (positiveLaplacian).domain, positiveLaplacian ⟨u,hu⟩=z • u := by
  constructor
  · rintro ⟨⟨x,hx⟩,h,he⟩; change x=u at he;subst u;exact ⟨hx,sub_eq_zero.mp h⟩
  · rintro ⟨hu,h⟩;exact ⟨⟨u,hu⟩,sub_eq_zero.mpr h,rfl⟩

theorem coeff_off_level {d : ℕ} {u : Space 2 1} (hu : u ∈ level 2 1 d) (i : Index 2 1) (hi : i.1≠d) :
    (basis 2 1).repr u i=0 := by
  rw [(basis 2 1).repr_apply_apply]
  obtain ⟨q,hq⟩ := basis_mode 2 1 i
  rw [←hq];exact orth 2 hi ⟨q,rfl⟩ hu

theorem level_eigen {d : ℕ} {u : Space 2 1} (hu : u ∈ level 2 1 d) : u ∈ eigenspace (band d) := by
  let B := basis 2 1
  have hx (i : Index 2 1) : (eigenvalue i : ℂ)*B.repr u i = (band d:ℂ)*B.repr u i := by
    by_cases h : i.1=d
    · simp [eigenvalue,h]
    · rw [show B.repr u i=0 from coeff_off_level hu i h,mul_zero,mul_zero]
  have hdom : u ∈ (positiveLaplacian).domain := by
    rw [domain_iff]; simp only [←show B=basis 2 1 from rfl,hx]
    exact (B.repr u).memℓp.const_mul (band d:ℂ)
  refine (mem_eigenspace _ _).mpr ⟨hdom,B.repr.injective ?_⟩
  ext i;rw [map_smul];change B.repr (operator B (eigenvalue) ⟨u,hdom⟩) i = _
  rw [repr_operator];exact hx i

theorem coeff_eigen {z : ℂ} {u : Space 2 1} (hu : u ∈ eigenspace z) (i : Index 2 1) :
    (eigenvalue i : ℂ)*(basis 2 1).repr u i = z*(basis 2 1).repr u i := by
  obtain ⟨hx,hh⟩ := (mem_eigenspace z u).mp hu
  let x : (operator (basis 2 1) (eigenvalue)).domain := ⟨u,hx⟩
  have heq : operator (basis 2 1) (eigenvalue) x = z • u := hh
  have h := repr_operator (basis 2 1) (eigenvalue) x i
  rw [heq,map_smul] at h
  exact h.symm

theorem eigen_level {d : ℕ} {u : Space 2 1} (hu : u ∈ eigenspace (band d)) : u ∈ level 2 1 d := by
  let B := basis 2 1
  have hx (i : Index 2 1) (hi : i.1≠d) : B.repr u i = 0 := by
    have h := coeff_eigen hu i
    have hm : ((eigenvalue i : ℂ)-(band d:ℂ))*B.repr u i=0 := by dsimp [B];linear_combination h
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (by exact_mod_cast (band_strict).injective.ne hi))
  apply (level 2 1 d).isClosed_of_finiteDimensional.mem_of_tendsto (B.hasSum_repr u)
  filter_upwards [] with s
  apply Submodule.sum_mem;intro i _
  by_cases hi : i.1=d
  · apply Submodule.smul_mem;obtain ⟨p,hp⟩ := basis_mode 2 1 i
    rw [←show basis 2 1 i = B i from rfl,←hp,←hi];exact ⟨p,rfl⟩
  · rw [hx i hi,zero_smul];exact (level 2 1 d).zero_mem

theorem exact_eigenspace (d : ℕ) : eigenspace (band d) = level 2 1 d :=
  le_antisymm (fun _ => eigen_level) (fun _ => level_eigen)

theorem exact_multiplicity (d : ℕ) : Module.finrank ℂ (eigenspace (band d)) =
    mult 2 1 d := by rw [exact_eigenspace,level_dim]


theorem dimension (j:ℕ):2*mult 2 1 j=(j+1)*(j+2)*(2*j+3):=by
  unfold mult;rw [Nat.add_comm 1 j];exact DibaryonNormalDynamics.dimension j
theorem positiveMult (j:ℕ):0<mult 2 1 j:=by
  have H:=dimension j;have Z:0<(j+1)*(j+2)*(2*j+3):=by positivity
  omega
def cutoff (m:ℕ):Finset (Index 2 1):=(Finset.range m).sigma (fun j=>(Finset.univ:Finset (Fin (mult 2 1 j))))
theorem escapes:Escapes (eigenvalue):=by
  intro a;obtain ⟨m,hm⟩:=exists_nat_gt a;refine ⟨cutoff m,?_⟩;intro i hi
  have hx : m  ≤  i.1:=by simpa [cutoff] using hi
  have hc:(m:ℝ) ≤ i.1:=by exact_mod_cast hx
  change a ≤ 4*i.1*(i.1+3)
  nlinarith [sq_nonneg (i.1:ℝ),Nat.cast_nonneg (α:=ℝ) i.1]
theorem misses (z:ℂ):(¬∃j:ℕ,z=(band j:ℂ))↔∀i:Index 2 1,(eigenvalue i:ℂ)≠z:=by
  constructor
  · intro h i e;exact h ⟨i.1,e.symm⟩
  · rintro h ⟨j,e⟩;exact h ⟨j,⟨0,positiveMult j⟩⟩ e.symm
theorem spectrum_exact (z:ℂ):¬Regular (positiveLaplacian) z↔∃j:ℕ,z=(band j:ℂ):=by
  rw [positiveLaplacian,regular_iff _ _ _ (escapes)];exact (not_congr (misses z).symm).trans not_not
theorem compact_inverse (z:ℂ) (hz:¬∃j:ℕ,z=(band j:ℂ)):
    ∃R:Space 2 1→L[ℂ]Space 2 1,Resolves (positiveLaplacian) z R ∧ IsCompactOperator R:=
  compact_resolvent _ _ _ (escapes) ((misses z).mp hz)
end AdS4CFT3.DibaryonNormalSpectrum
#print axioms AdS4CFT3.DibaryonNormalSpectrum.exact_eigenspace
#print axioms AdS4CFT3.DibaryonNormalSpectrum.spectrum_exact
#print axioms AdS4CFT3.DibaryonNormalSpectrum.compact_inverse
