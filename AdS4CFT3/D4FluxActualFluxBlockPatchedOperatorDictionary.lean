import AdS4CFT3.D4FluxActualIndependentFluxBlockOrbit
import AdS4CFT3.D4FluxActualVacuumReferencePatching

/-! # Nonuniform magnetic sectors: actual balanced four-flavor dictionary

A GNO profile with several distinct magnetic charges has an independent
bifundamental color action on each equal-flux block. On the diagonalizable
vacuum orbit, the independent Weyl average of the actual polynomial
factorizes by block. Lift these factors by the true ratio chart
construction and patch the reference choices independently. Blocks
of zero electric row degree are constant, including zero-rank blocks.
The resulting function recovers *every* block-balanced Weyl polynomial
and carries precisely the independent determinant characters.
This is a classical vacuum dictionary and does not assume off-shell
polynomial extension or full quantum monopole cohomology. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualFluxBlockPatchedOperatorDictionary
open Matrix MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorPhysicalSelection (Slot)
open D4FluxActualMultiflavorBlockSemiInvariant (Letters diagonalLetters colorAction)
open D4FluxActualReferenceRatioTrace (UnitMat)
open D4FluxActualMultiflavorResidualRing (WeylInvariant)
open D4FluxActualBalancedBlockChartCovariants (Balanced balanced_scale)
open D4FluxActualVacuumReferencePatching
open D4FluxActualIndependentFluxBlockOrbit

theorem zero_weight_constant {n:ℕ} {F:Polys n} (H:Balanced 0 F) (x:Slot n→ℂ):
    eval x F=eval (fun _=>0) F:=by
  have E:=balanced_scale H (fun _=>0) x
  simpa using E.symm

theorem actual_single_block {n p:ℕ} (F:Polys n) (H:Balanced p F)
    (W:WeylInvariant F):
    ∃L:Letters n→ℂ,
      (∀x:Slot n→ℂ,L (diagonalLetters (fun i a=>x (i,a)))=eval x F) ∧
      (∀A:Letters n,DiagonalizableVacuum A→∀U W:UnitMat n,
        L (colorAction U.val W.val A)=U.val.det^p*W.val.det^p*L A):=by
  by_cases hp:p=0
  · subst p
    refine ⟨fun _=>eval (fun _=>0) F,?_,?_⟩
    · intro x;exact (zero_weight_constant H x).symm
    · intro A h U V;simp
  · obtain ⟨Q,D,C⟩:=complete_patched_dictionary F H W (Nat.pos_of_ne_zero hp)
    refine ⟨patched p Q,?_,C⟩
    intro x;exact D (fun i a=>x (i,a))

variable {b:ℕ} (rank:Fin b→ℕ)
abbrev Config:=∀c:Fin b,Letters (rank c)
abbrev Gauge:=∀c:Fin b,UnitMat (rank c)
def action (U W:Gauge rank) (A:Config rank):Config rank:=
  fun c=>colorAction (U c).val (W c).val (A c)
def diagonalConfiguration (x:Cartan rank):Config rank:=
  fun c=>diagonalLetters (fun i a=>x c (i,a))
def vacuum (A:Config rank):Prop:=∀c:Fin b,DiagonalizableVacuum (A c)
def character (p:Fin b→ℕ) (U W:Gauge rank):ℂ:=
  ∏c:Fin b,(U c).val.det^(p c)*(W c).val.det^(p c)
theorem block_perm_card_nonzero:
    (Fintype.card (BlockPerm rank):ℂ)≠0:=by
  letI:Nonempty (BlockPerm rank):=⟨fun _=>1⟩
  exact_mod_cast Fintype.card_ne_zero

/-- All polynomial operators in the actual nonuniform flux-sector
    Cartan ring lift to honest functions on block diagonalizable
    vacua, with the exact separate gauge characters even across
    zero-weight and zero-row strata. -/
theorem complete_nonuniform_dictionary (p:Fin b→ℕ) (F:BlockPoly rank)
    (H:BlockBalanced rank p F) (W:BlockInvariant rank F):
    ∃L:Config rank→ℂ,
      (∀x:Cartan rank,L (diagonalConfiguration rank x)=evaluate rank F x) ∧
      (∀A:Config rank,vacuum rank A→∀U W:Gauge rank,
        L (action rank U W A)=character rank p U W*L A):=by
  classical
  have each (d:Ex rank) (c:Fin b):
      ∃L:Letters (rank c)→ℂ,
        ((d∈F.support)→∀x:Slot (rank c)→ℂ,L (diagonalLetters (fun i a=>x (i,a)))=
          eval x (orbit rank d c)) ∧
        ((d∈F.support)→∀A:Letters (rank c),DiagonalizableVacuum A→∀U W:UnitMat (rank c),
          L (colorAction U.val W.val A)=(U.val.det^(p c))*(W.val.det^(p c))*L A):=by
    by_cases hd:d∈F.support
    · obtain ⟨L,D,C⟩:=actual_single_block (orbit rank d c)
        (orbit_balanced rank d c (p c) (H d hd c)) (orbit_weyl rank d c)
      exact ⟨L,fun _=>D,fun _=>C⟩
    · exact ⟨0,fun h=>(hd h).elim,fun h=>(hd h).elim⟩
  choose B BD BC using each
  let L:Config rank→ℂ:=fun A=>(Fintype.card (BlockPerm rank):ℂ)⁻¹*
      ∑d∈F.support,F.coeff d*∏c:Fin b,B d c (A c)
  refine ⟨L,?_,?_⟩
  · intro x
    change _*(∑d∈F.support,F.coeff d*∏c:Fin b,B d c (diagonalLetters (fun i a=>x c (i,a))))=_
    have E:(∑d∈F.support,F.coeff d*∏c:Fin b,B d c (diagonalLetters (fun i a=>x c (i,a))))=
        ∑d∈F.support,F.coeff d*∏c:Fin b,eval (x c) (orbit rank d c):=by
      apply Finset.sum_congr rfl;intro d hd
      congr 1
      apply Finset.prod_congr rfl;intro c _
      exact BD d c hd (x c)
    rw [E,←actual_block_orbit_expansion rank W x,←mul_assoc,inv_mul_cancel₀ (block_perm_card_nonzero rank),one_mul]
  · intro A h U V
    have E (d:Ex rank) (hd:d∈F.support):
        (∏c:Fin b,B d c (colorAction (U c).val (V c).val (A c)))=
          character rank p U V*∏c:Fin b,B d c (A c):=by
      rw [character,←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl;intro c _
      exact BC d c hd (A c) (h c) (U c) (V c)
    have S:(∑d∈F.support,F.coeff d*∏c:Fin b,B d c (colorAction (U c).val (V c).val (A c)))=
        character rank p U V*(∑d∈F.support,F.coeff d*∏c:Fin b,B d c (A c)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro d hd
      rw [E d hd];ring
    change _*(∑d∈F.support,F.coeff d*∏c:Fin b,B d c (colorAction (U c).val (V c).val (A c)))=
      character rank p U V*(_*(∑d∈F.support,F.coeff d*∏c:Fin b,B d c (A c)))
    rw [S];ring
end AdS4CFT3.D4FluxActualFluxBlockPatchedOperatorDictionary
#print axioms AdS4CFT3.D4FluxActualFluxBlockPatchedOperatorDictionary.complete_nonuniform_dictionary
