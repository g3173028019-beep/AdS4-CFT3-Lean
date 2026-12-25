import AdS4CFT3.D4FluxActualBalancedBlockChartCovariants

/-! # Exact independent equal-flux block Weyl orbit factors

A nonuniform GNO profile partitions the branes into equal-flux
blocks. Its actual Cartesian polynomial coordinates are the
dependent union of four-flavor slots of each block. The Weyl
symmetry within each block is independent. The actual orbit
average of a monomial over that product group factors as the
product of actual individual-block orbit polynomials. Each
block orbit is balanced in its own physical electric row degree
and is genuinely Weyl invariant, including repeated rows.
This is the finite Cartan factorization needed for blockwise
non-diagonal covariant lifting; it is not a proof of the
differential monopole BPS equations. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualIndependentFluxBlockOrbit
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorPhysicalSelection (Slot)
open D4FluxActualSingleFlavorDressingImage (ActualExponent permuteSlots)
open D4FluxActualMultiflavorResidualRing (row weight WeylInvariant)
open D4FluxActualBalancedBlockChartCovariants (Balanced)
variable {b:ℕ} (rank:Fin b→ℕ)
abbrev Vars:=Σc:Fin b,Slot (rank c)
abbrev BlockPoly:=MvPolynomial (Vars rank) ℂ
abbrev Ex:=Vars rank→₀ℕ
abbrev BlockPerm:=∀c:Fin b,Equiv.Perm (Fin (rank c))
abbrev Cartan:=∀c:Fin b,Slot (rank c)→ℂ
def exponent (d:Ex rank) (c:Fin b):ActualExponent (rank c):=
  Finsupp.equivFunOnFinite.symm (fun ia=>d ⟨c,ia⟩)
@[simp] theorem exponent_entry (d:Ex rank) (c:Fin b) (ia:Slot (rank c)):
    exponent rank d c ia=d ⟨c,ia⟩:=rfl
def evaluate (F:BlockPoly rank) (x:Cartan rank):ℂ:=
  eval (fun v:Vars rank=>x v.1 v.2) F
def act (π:BlockPerm rank) (x:Cartan rank):Cartan rank:=
  fun c=>x c ∘ permuteSlots (π c)
def BlockInvariant (F:BlockPoly rank):Prop:=
  ∀π:BlockPerm rank,∀x:Cartan rank,evaluate rank F (act rank π x)=evaluate rank F x
def BlockBalanced (p:Fin b→ℕ) (F:BlockPoly rank):Prop:=
  ∀d∈F.support,∀c:Fin b,∀i:Fin (rank c),weight (row (exponent rank d c) i)=p c
def orbit (d:Ex rank) (c:Fin b):Polys (rank c):=
  ∑π:Equiv.Perm (Fin (rank c)),rename (permuteSlots π) (monomial (exponent rank d c) 1)
theorem monomial_factor (d:Ex rank) (a:ℂ) (x:Cartan rank):
    evaluate rank (monomial d a) x=
      a*∏c:Fin b,eval (x c) (monomial (exponent rank d c) 1):=by
  classical
  rw [evaluate,eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fintype.prod_sigma]
  simp only [eval_monomial,one_mul,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),exponent_entry]
theorem block_row_after_permute {n:ℕ} (d:ActualExponent n) (π:Equiv.Perm (Fin n)) (i:Fin n):
    row (d.mapDomain (permuteSlots π)) i=row d (π.symm i):=by
  funext a
  change (d.mapDomain (π.prodCongr (Equiv.refl (Fin 4)))) (i,a)=d (π.symm i,a)
  rw [Finsupp.mapDomain_equiv_apply];rfl
theorem orbit_balanced (d:Ex rank) (c:Fin b) (p:ℕ)
    (H:∀i:Fin (rank c),weight (row (exponent rank d c) i)=p):
    Balanced p (orbit rank d c):=by
  classical
  intro e he i
  have E:(orbit rank d c).coeff e≠0:=mem_support_iff.mp he
  unfold orbit at E
  rw [coeff_sum] at E
  have W:∃π:Equiv.Perm (Fin (rank c)),(exponent rank d c).mapDomain (permuteSlots π)=e:=by
    by_contra! Z
    apply E
    apply Finset.sum_eq_zero;intro π _
    rw [rename_monomial,coeff_monomial,if_neg (Ne.symm (Z π))]
  obtain ⟨π,rfl⟩:=W
  rw [block_row_after_permute];exact H _
theorem orbit_weyl (d:Ex rank) (c:Fin b):WeylInvariant (orbit rank d c):=by
  intro π
  unfold orbit
  rw [map_sum]
  have E (σ:Equiv.Perm (Fin (rank c))):
      rename (permuteSlots π) (rename (permuteSlots σ) (monomial (exponent rank d c) (1:ℂ)))=
      rename (permuteSlots (π*σ)) (monomial (exponent rank d c) (1:ℂ)):=by
    rw [rename_rename];rfl
  simp_rw [E]
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun σ=>rename (permuteSlots σ) (monomial (exponent rank d c) (1:ℂ)))
/-- Factorized Weyl orbit on the actual dependent-product Cartan
    configuration, before any normalization of the orbit. -/
theorem orbit_factor (d:Ex rank) (x:Cartan rank):
    (∑π:BlockPerm rank,evaluate rank (monomial d (1:ℂ)) (act rank π x))=
      ∏c:Fin b,eval (x c) (orbit rank d c):=by
  classical
  simp only [monomial_factor,one_mul,act,orbit,map_sum,eval_rename]
  exact (Fintype.prod_sum (fun c (π:Equiv.Perm (Fin (rank c)))=>
    eval (x c ∘ permuteSlots π) (monomial (exponent rank d c) (1:ℂ)))).symm
theorem block_average_expansion (F:BlockPoly rank) (x:Cartan rank):
    (∑π:BlockPerm rank,evaluate rank F (act rank π x))=
      ∑d∈F.support,F.coeff d*∏c:Fin b,eval (x c) (orbit rank d c):=by
  classical
  have E (π:BlockPerm rank):
      evaluate rank F (act rank π x)=∑d∈F.support,F.coeff d*evaluate rank (monomial d 1) (act rank π x):=by
    calc
      _=evaluate rank (∑d∈F.support,monomial d (F.coeff d)) (act rank π x):=by rw [F.support_sum_monomial_coeff]
      _=_:=by
        unfold evaluate;rw [map_sum]
        apply Finset.sum_congr rfl;intro d _
        rw [show monomial d (F.coeff d)=C (F.coeff d)*monomial d 1 by rw [C_mul_monomial,mul_one],map_mul,eval_C]
  simp_rw [E]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro d _
  rw [←Finset.mul_sum,orbit_factor]
theorem actual_block_orbit_expansion {F:BlockPoly rank} (H:BlockInvariant rank F)
    (x:Cartan rank):
    (Fintype.card (BlockPerm rank):ℂ)*evaluate rank F x=
      ∑d∈F.support,F.coeff d*∏c:Fin b,eval (x c) (orbit rank d c):=by
  have E:=block_average_expansion rank F x
  have I (π:BlockPerm rank):evaluate rank F (act rank π x)=evaluate rank F x:=H π x
  simp only [I,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at E
  exact E
end AdS4CFT3.D4FluxActualIndependentFluxBlockOrbit
#print axioms AdS4CFT3.D4FluxActualIndependentFluxBlockOrbit.orbit_balanced
#print axioms AdS4CFT3.D4FluxActualIndependentFluxBlockOrbit.actual_block_orbit_expansion
