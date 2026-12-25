import AdS4CFT3.D4FluxActualABJMChiralSignedBlockCovariant
import AdS4CFT3.D4FluxActualIndependentFluxBlockOrbit

/-! # Complete nonuniform signed GNO repeated-block chart dictionary

In a matched signed GNO profile each distinct flux block
has its own constant signed row weight q_c=k m_c, which may
be positive, negative, or zero. The actual block Weyl orbit
average factors into independent block orbit polynomials;
in every block their signed row weights are preserved.
Use the genuine signed two-node local covariant in each
invertible-reference A₁ chart, multiply the exact block
characters and sum over the original polynomial support.
This produces every actual nonuniform signed diagonal
operator's block-chart lift, with the precise independent
determinant powers and exact recovery. It is a chart-local
classical result, not full nonabelian quantum BPS cohomology. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralNonuniformSignedBlockCharts
open MvPolynomial
open D4FluxActualSingleFlavorDressingImage (permuteSlots)
open D4FluxActualMultiflavorResidualRing (row)
open D4FluxActualABJMChiralSignedRowSelection (signedWeight)
open D4FluxActualABJMChiralSignedBlockCovariant (UniformSigned signedCovariant complete_actual_signed_block_lift)
open D4FluxActualABJMChiralSignedReferenceChart (ChiralChart gaugeChart cartanChart)
open D4FluxActualReferenceRatioTrace (UnitMat)
open D4FluxActualMultiflavorBlockSemiInvariant (Mat)
open D4FluxActualIndependentFluxBlockOrbit
  (Ex BlockPoly Cartan BlockPerm BlockInvariant exponent evaluate orbit orbit_weyl block_row_after_permute actual_block_orbit_expansion)
variable {b:ℕ} (rank:Fin b→ℕ)
def BlockSigned (q:Fin b→ℤ) (F:BlockPoly rank):Prop:=
  ∀d∈F.support,∀c:Fin b,∀i:Fin (rank c),signedWeight (row (exponent rank d c) i)=q c
theorem orbit_signed (d:Ex rank) (c:Fin b) (q:ℤ)
    (H:∀i:Fin (rank c),signedWeight (row (exponent rank d c) i)=q):
    UniformSigned q (orbit rank d c):=by
  classical
  intro e he i
  have E:(orbit rank d c).coeff e≠0:=mem_support_iff.mp he
  unfold orbit at E
  rw [coeff_sum] at E
  have W:∃π:Equiv.Perm (Fin (rank c)),(exponent rank d c).mapDomain (permuteSlots π)=e:=by
    by_contra! Z
    apply E
    apply Finset.sum_eq_zero
    intro π _
    rw [rename_monomial,coeff_monomial,if_neg (Ne.symm (Z π))]
  obtain ⟨π,rfl⟩:=W
  rw [block_row_after_permute]
  exact H _
abbrev Config:=∀c:Fin b,ChiralChart (rank c)
abbrev Gauge:=∀c:Fin b,UnitMat (rank c)
def action (U V:Gauge rank) (A:Config rank):Config rank:=fun c=>gaugeChart (U c) (V c) (A c)
def cartanConfig (x:Cartan rank) (h:∀c i,x c (i,0)≠0):Config rank:=
  fun c=>cartanChart (fun i a=>x c (i,a)) (h c)
def character (q:Fin b→ℤ) (U V:Gauge rank):ℂ:=
  ∏c:Fin b,(U c).val.det^(q c)*(↑(V c)⁻¹:Mat (rank c)).det^(q c)
theorem card_nonzero:(Fintype.card (BlockPerm rank):ℂ)≠0:=by
  letI:Nonempty (BlockPerm rank):=⟨fun _=>1⟩
  exact_mod_cast Fintype.card_ne_zero
theorem complete_signed_nonuniform_chart (q:Fin b→ℤ) (F:BlockPoly rank)
    (H:BlockSigned rank q F) (W:BlockInvariant rank F):
    ∃L:Config rank→ℂ,
      (∀x:Cartan rank,∀h:∀c i,x c (i,0)≠0,L (cartanConfig rank x h)=evaluate rank F x)∧
      (∀A:Config rank,∀U V:Gauge rank,L (action rank U V A)=character rank q U V*L A):=by
  classical
  have each(d:Ex rank) (c:Fin b):∃L:ChiralChart (rank c)→ℂ,
      ((d∈F.support)→∀x:Cartan rank,∀h:∀c i,x c (i,0)≠0,
        L (cartanConfig rank x h c)=eval (x c) (orbit rank d c))∧
      ((d∈F.support)→∀A:ChiralChart (rank c),∀U V:UnitMat (rank c),
        L (gaugeChart U V A)=U.val.det^(q c)*(↑V⁻¹:Mat (rank c)).det^(q c)*L A):=by
    by_cases hd:d∈F.support
    · obtain ⟨Q,D,C⟩:=complete_actual_signed_block_lift (q c) (orbit rank d c)
        (orbit_signed rank d c _ (H d hd c)) (orbit_weyl rank d c)
      refine ⟨signedCovariant (q c) Q,?_,fun _=>C⟩
      intro _ x h
      exact D (fun i a=>x c (i,a)) (h c)
    · exact ⟨0,fun h=>(hd h).elim,fun h=>(hd h).elim⟩
  choose L LD LC using each
  let out:Config rank→ℂ:=fun A=>(Fintype.card (BlockPerm rank):ℂ)⁻¹*
    ∑d∈F.support,F.coeff d*∏c:Fin b,L d c (A c)
  refine ⟨out,?_,?_⟩
  · intro x h
    change _*(∑d∈F.support,F.coeff d*∏c:Fin b,L d c (cartanConfig rank x h c))=_
    have E:(∑d∈F.support,F.coeff d*∏c:Fin b,L d c (cartanConfig rank x h c))=
        ∑d∈F.support,F.coeff d*∏c:Fin b,eval (x c) (orbit rank d c):=by
      apply Finset.sum_congr rfl
      intro d hd
      rw [show (∏c:Fin b,L d c (cartanConfig rank x h c))=∏c:Fin b,eval (x c) (orbit rank d c)
        from Finset.prod_congr rfl (fun c _=>LD d c hd x h)]
    rw [E,←actual_block_orbit_expansion rank W x,←mul_assoc,inv_mul_cancel₀ (card_nonzero rank),one_mul]
  · intro A U V
    have E(d:Ex rank) (hd:d∈F.support):
        (∏c:Fin b,L d c (gaugeChart (U c) (V c) (A c)))=character rank q U V*∏c:Fin b,L d c (A c):=by
      rw [character,←Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun c _=>LC d c hd (A c) (U c) (V c))
    have S:(∑d∈F.support,F.coeff d*∏c:Fin b,L d c (gaugeChart (U c) (V c) (A c)))=
        character rank q U V*(∑d∈F.support,F.coeff d*∏c:Fin b,L d c (A c)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [E d hd]
      ring
    change _*(∑d∈F.support,F.coeff d*∏c:Fin b,L d c (gaugeChart (U c) (V c) (A c)))=_
    rw [S]
    unfold out
    ring
end AdS4CFT3.D4FluxActualABJMChiralNonuniformSignedBlockCharts
#print axioms AdS4CFT3.D4FluxActualABJMChiralNonuniformSignedBlockCharts.complete_signed_nonuniform_chart
