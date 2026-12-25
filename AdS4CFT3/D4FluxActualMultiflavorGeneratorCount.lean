import AdS4CFT3.D4FluxActualMultiflavorFiniteTraceBound
import Mathlib.Data.Sym.Card

/-! # Exact candidate generator count for arbitrary finite N and level k

The finite upper generator set consists of genuine mixed row
traces of weights k,2k,...,Nk. The degree-zero trace is the constant
N and adds no generator. Four nonnegative flavor exponents
of sum km have binomial count (km+3 choose 3). The actual finite
generator family is in bijection with the disjoint union of these
row shells. This is an explicit upper count, not a claim of
minimality or algebraic independence for the multiflavor ring. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualMultiflavorGeneratorCount
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualMultiflavorResidualRing (Row weight rowMonomial trace physicalRing)
open D4FluxActualVeroneseBraneLetters (weight_zero_iff rowMonomial_zero degreeKRows)
open D4FluxActualMultiflavorFiniteTraceBound (FiniteGenerator actual_finitely_generated)
abbrev PositiveGenerator (N k:ℕ):={r:Row // k∣weight r ∧ weight r≤k*N ∧ 0<weight r}
instance (N k:ℕ):Fintype (PositiveGenerator N k):=Fintype.ofInjective
    (fun r=>(⟨r.val,r.property.1,r.property.2.1⟩:FiniteGenerator N k))
    (by intro r s e;exact Subtype.ext (congrArg (fun q:FiniteGenerator N k=>q.val) e))
theorem zero_trace (N:ℕ):trace (N:=N) (0:Row)=(N:Polys N):=by
  simp [trace,rowMonomial_zero]
theorem positive_generation (N k:ℕ) [NeZero k]:
    physicalRing N k=Algebra.adjoin ℂ (Set.range (fun r:PositiveGenerator N k=>trace r.val)):=by
  rw [actual_finitely_generated]
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro p ⟨r,rfl⟩
    by_cases h:0<weight r.val
    · exact Algebra.subset_adjoin ⟨⟨r.val,r.property.1,r.property.2,h⟩,rfl⟩
    · have E:r.val=0:=(weight_zero_iff _).mp (by omega)
      change trace r.val∈_
      rw [E,zero_trace]
      exact Subalgebra.natCast_mem _ _
  · apply Algebra.adjoin_le
    rintro p ⟨r,rfl⟩
    exact Algebra.subset_adjoin ⟨⟨r.val,r.property.1,r.property.2.1⟩,rfl⟩
theorem index_exists {N k:ℕ} [NeZero k] (r:PositiveGenerator N k):
    ∃j:Fin N,weight r.val=k*(j.val+1):=by
  obtain ⟨m,hm⟩:=r.property.1
  have K:0<k:=Nat.pos_of_ne_zero (NeZero.ne k)
  have M:m≤N:=by
    have H:=r.property.2.1
    rw [hm] at H
    exact Nat.le_of_mul_le_mul_left H K
  have P:0<m:=by
    by_contra! H
    have E:=r.property.2.2
    rw [hm,show m=0 by omega] at E
    simp at E
  refine ⟨⟨m-1,by omega⟩,?_⟩
  change weight r.val=k*(m-1+1)
  rw [hm,Nat.sub_add_cancel P]
def shellToPositive {N k:ℕ} [NeZero k] (x:Σj:Fin N,degreeKRows (k*(j.val+1))):PositiveGenerator N k:=
  ⟨x.2.val,⟨x.1.val+1,x.2.property⟩,
    by rw [x.2.property];exact Nat.mul_le_mul_left k x.1.isLt,
    by rw [x.2.property];exact Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne k)) (Nat.succ_pos _)⟩
theorem equal_shell_heq {N k:ℕ} {i j:Fin N} (e:i=j) (r:Row)
    (H:weight r=k*(i.val+1)) (K:weight r=k*(j.val+1)):
    HEq (⟨r,H⟩:degreeKRows (k*(i.val+1))) (⟨r,K⟩:degreeKRows (k*(j.val+1))) :=by
  subst j;rfl
def generatorEquiv (N k:ℕ) [NeZero k]:
    PositiveGenerator N k≃Σj:Fin N,degreeKRows (k*(j.val+1)) where
  toFun r:=⟨Classical.choose (index_exists r),⟨r.val,Classical.choose_spec (index_exists r)⟩⟩
  invFun:=shellToPositive
  left_inv r:=Subtype.ext rfl
  right_inv x:=by
    rcases x with ⟨j,⟨r,H⟩⟩
    let q:=shellToPositive (N:=N) (k:=k) ⟨j,⟨r,H⟩⟩
    let i:=Classical.choose (index_exists q)
    have E:weight r=k*(i.val+1):=Classical.choose_spec (index_exists q)
    have T:k*(i.val+1)=k*(j.val+1):=E.symm.trans H
    have J:=Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne k)) T
    have F:i=j:=Fin.ext (by omega)
    exact Sigma.ext F (equal_shell_heq F r E H)
theorem row_shell_count (d:ℕ):Fintype.card (degreeKRows d)=(d+3).choose 3:=by
  classical
  let A:degreeKRows d≃{e:Fin 4→₀ℕ//e.degree=d}:=
  { toFun:=fun r=>⟨Finsupp.equivFunOnFinite.symm r.val,by
      rw [Finsupp.degree_eq_sum];exact r.property⟩
    invFun:=fun e=>⟨e.val,by rw [weight,←Finsupp.degree_eq_sum];exact e.property⟩
    left_inv:=fun r=>Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply _)
    right_inv:=fun e=>Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply _) }
  let E:Sym (Fin 4) d≃{e:Fin 4→₀ℕ//e.degree=d}:=Sym.equivNatSum (Fin 4) d
  rw [Fintype.card_congr (A.trans E.symm),Sym.card_sym_eq_choose,Fintype.card_fin]
  rw [show 4+d-1=d+3 by omega,←Nat.choose_symm (n:=d+3) (k:=d) (by omega)]
  congr 1;omega
theorem exact_positive_generator_count (N k:ℕ) [NeZero k]:
    Fintype.card (PositiveGenerator N k)=
      ∑j:Fin N,(k*(j.val+1)+3).choose 3:=by
  rw [Fintype.card_congr (generatorEquiv N k),Fintype.card_sigma]
  apply Finset.sum_congr rfl;intro j _
  exact row_shell_count _
end AdS4CFT3.D4FluxActualMultiflavorGeneratorCount
#print axioms AdS4CFT3.D4FluxActualMultiflavorGeneratorCount.positive_generation
#print axioms AdS4CFT3.D4FluxActualMultiflavorGeneratorCount.exact_positive_generator_count
