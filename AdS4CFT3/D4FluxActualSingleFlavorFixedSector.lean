import AdS4CFT3.D4FluxActualSingleFlavorDressingImage
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Actual single-flavor classical half-BPS fixed-charge sector

The physical homogeneous lattice/Weyl invariant polynomial space has
exactly the Schur states of the corresponding GNO box number as a basis.
This establishes finite-rank degeneracy directly on the actual invariant
polynomials, rather than only on labels of the radial occupation model.
The finite-rank charge count is valid at each nonzero level k and every
N, including the empty and zero-charge sectors. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSingleFlavorFixedSector
open MvPolynomial
open D4FluxActualEigenvalueDiagonalFactors (P)
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSchurQuotient (sea dress schur dressedSchur)
open D4FluxActualSchurGrading (schur_permutation)
open D4FluxActualSchurChamberBasis (chamber mem_chamber actual_spanning symmetric_chamber_degree)
open D4FluxActualAlternatingCoefficientChamber (Symmetric)
open D4FluxActualSingleFlavorDressingImage
open D4FluxActualSchurFermiDictionary (state state_independent true_charge)
open D4FluxHalfBPSFermiSea
abbrev Labels (N J:ℕ):={m:GNO N // boxes m=J}
abbrev Filled (N J:ℕ):={u:Occupation N // momentum u=J+staircase N}
theorem electric_degree {N:ℕ} (k:ℕ) (a:Fin 4) (d:Fin N→₀ℕ):
    (electric k a d).degree=k*d.degree:=by
  rw [Finsupp.degree_eq_sum,Fintype.sum_prod_type,Finsupp.degree_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  simp [electric,D4FluxActualSchurIndependence.entry]
theorem undressed_degree {N k J:ℕ} [NeZero k] (a:Fin 4) (q:P N)
    (h:(dress k a q).IsHomogeneous (k*J)):q.IsHomogeneous J:=by
  intro d hd
  have H:(dress k a q).coeff (electric k a d)≠0:=by
    rwa [actual_coeff]
  have E:=h H
  change Finsupp.weight (1:Fin N × Fin 4→ℕ) (electric k a d)=_ at E
  rw [Pi.one_def,←Finsupp.degree_eq_weight_one,electric_degree] at E
  change Finsupp.weight (1:Fin N→ℕ) d=J
  rw [Pi.one_def,←Finsupp.degree_eq_weight_one]
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne k)) E
def Sector (N k J:ℕ) (a:Fin 4):Submodule ℂ (Polys N) where
  carrier:={p | p.IsHomogeneous (k*J) ∧ InFlavorLattice k a p ∧
    ∀π:Equiv.Perm (Fin N),rename (permuteSlots π) p=p}
  zero_mem':=by
    refine ⟨isHomogeneous_zero _ _ _,?_,?_⟩
    · intro d hd;simpa using hd
    · simp
  add_mem':=by
    intro p q hp hq
    rcases hp with ⟨dp,lp,wp⟩;rcases hq with ⟨dq,lq,wq⟩
    refine ⟨dp.add dq,?_,?_⟩
    · intro d hd
      have H:p.coeff d≠0 ∨ q.coeff d≠0:=by
        by_contra! h
        have E:=mem_support_iff.mp hd
        simp [MvPolynomial.coeff_add,h.1,h.2] at E
      rcases H with H|H
      · exact lp d (mem_support_iff.mpr H)
      · exact lq d (mem_support_iff.mpr H)
    · intro π;simp [map_add,wp π,wq π]
  smul_mem':=by
    intro c p hp
    rcases hp with ⟨dp,lp,wp⟩
    refine ⟨?_,?_,?_⟩
    · simpa [smul_eq_C_mul] using dp.C_mul c
    · intro d hd
      apply lp d;apply mem_support_iff.mpr;intro Z
      have E:=mem_support_iff.mp hd
      simp [smul_eq_C_mul,coeff_C_mul,Z] at E
    · intro π;simp [smul_eq_C_mul,map_mul,wp π]
theorem state_mem {N k J:ℕ} (a:Fin 4) (m:Labels N J):
    state k a m.val∈Sector N k J a:=by
  refine ⟨?_,dress_in_lattice k a _,?_⟩
  · have E:=true_charge k a m.val
    simpa [RCharge,m.property] using E
  · intro π
    unfold state dressedSchur
    rw [←dress_permute,schur_permutation]
theorem arbitrary_spans {N k J:ℕ} [NeZero k] (a:Fin 4) {p:Polys N}
    (hp:p∈Sector N k J a):
    p∈Submodule.span ℂ (Set.range (fun m:Labels N J=>state k a m.val)):=by
  classical
  rcases hp with ⟨H,L,W⟩
  obtain ⟨q,rfl,_⟩:=(exact_image k a p).mp L
  have Q:=undressed_degree (J:=J) a q H
  have S:Symmetric q:=(symmetry_of_dressed k a q).mpr W
  rw [actual_spanning k a q S]
  apply Submodule.sum_mem;intro d hd
  have U:StrictMono (fun i:Fin N=>d i):=(mem_chamber.mp hd).2
  let u:Occupation N:=⟨fun i=>d i,U⟩
  have D:=symmetric_chamber_degree Q hd
  have E:momentum u=J+staircase N:=by
    change (∑i:Fin N,d i)=J+∑i:Fin N,i.val
    rw [←Finsupp.degree_eq_sum,D,Nat.add_comm]
  let m:GNO N:=unfill u
  have B:boxes m=J:=by
    have F:=sum_occupied m
    have G:fill m=u:=fill_unfill u
    rw [G,E] at F
    omega
  have F:dressedSchur k a (fun i:Fin N=>d i)=state k a m:=by
    unfold state;rw [show fill m=u from fill_unfill u]
  rw [F,←smul_eq_C_mul]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨⟨m,B⟩,rfl⟩
theorem exact_sector {N k J:ℕ} [NeZero k] (a:Fin 4):
    Submodule.span ℂ (Set.range (fun m:Labels N J=>state k a m.val))=Sector N k J a:=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro p ⟨m,rfl⟩;exact state_mem a m
  · intro p hp;exact arbitrary_spans a hp
theorem independent_fixed {N k J:ℕ} [NeZero k] (a:Fin 4):
    LinearIndependent ℂ (fun m:Labels N J=>state k a m.val):=
  (state_independent k a).comp Subtype.val Subtype.val_injective
def fixedBasis {N k J:ℕ} [NeZero k] (a:Fin 4):Module.Basis (Labels N J) ℂ (Sector N k J a):=
  (exact_sector (N:=N) (k:=k) (J:=J) a) ▸ Module.Basis.span (independent_fixed (N:=N) (k:=k) (J:=J) a)
instance {N J:ℕ}:Fintype (Labels N J):=Fintype.ofInjective
  (fun m i=> (⟨m.val.val i,by
    have E:m.val.val i≤boxes m.val:=Finset.single_le_sum (fun j _=>Nat.zero_le (m.val.val j)) (Finset.mem_univ i)
    rw [m.property] at E
    exact Nat.lt_succ_of_le E⟩:Fin (J+1)))
  (by intro m n E;apply Subtype.ext;apply Subtype.ext;funext i
      exact congrArg Fin.val (congrFun E i))
theorem actual_rank {N k J:ℕ} [NeZero k] (a:Fin 4):
    Module.finrank ℂ (Sector N k J a)=Fintype.card (Labels N J):=
  Module.finrank_eq_card_basis (fixedBasis (N:=N) (k:=k) (J:=J) a)
end AdS4CFT3.D4FluxActualSingleFlavorFixedSector
#print axioms AdS4CFT3.D4FluxActualSingleFlavorFixedSector.exact_sector
#print axioms AdS4CFT3.D4FluxActualSingleFlavorFixedSector.actual_rank
