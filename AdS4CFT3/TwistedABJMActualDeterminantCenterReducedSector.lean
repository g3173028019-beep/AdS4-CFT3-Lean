import AdS4CFT3.TwistedABJMActualDeterminantCenterMultiplicity
import AdS4CFT3.TwistedABJMActualCenterReducedWeightedReality
/-! # Genuine stabilizer-weighted center reduction within determinant sectors

The relative determinant label is constant on each actual diagonal
center block and is preserved by compensated antiunitarity.
Therefore the existing center reduction may be carried out
inside an individual normalized determinant sector, retaining
its actual multiplicities. In an occupied primitive label,
every block is free and its exact contribution is k times the
common true signed weight, without requiring coprime rank.
For nonprimitive labels the general multiplicity is retained.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ a ell:ℂ}{Y H:Flavors}

def actualCenterReducedDeterminantLabel(a:ℂ):ActualCenterReducedSpectrum N k τ Y→ℂ:=
  Quotient.lift (actualNormalizedRelativeDet a) (by
    intro o p E
    obtain ⟨b,B⟩:=MulAction.mem_orbit_iff.mp E
    rw [←B]
    unfold actualNormalizedRelativeDet
    rw [actual_orbital_relative_det_center])

theorem actual_center_reduced_det_label_out(a:ℂ)(q:ActualCenterReducedSpectrum N k τ Y):
    actualCenterReducedDeterminantLabel a q=actualNormalizedRelativeDet a q.out:=by
  have E:(Quotient.mk _ q.out:ActualCenterReducedSpectrum N k τ Y)=q:=Quotient.out_eq' _
  exact (congrArg (actualCenterReducedDeterminantLabel a) E).symm

theorem actual_center_reduced_det_label_anti(hk:0<k)(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀b,‖Y b‖=1)(B:balanced Y)(a:ℂ)(q:ActualCenterReducedSpectrum N k τ Y):
    actualCenterReducedDeterminantLabel a (actualCenterReducedAnti hk T nell L U B q)=actualCenterReducedDeterminantLabel a q:=by
  refine Quotient.inductionOn q ?_
  intro o
  exact actual_normalized_relative_det_anti hk T nell L U B a o

theorem actual_center_reduced_det_sector_multiplicity_weighted
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑b:Fin 4,n b=2*(1-(g:ℤ)))(ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(a ρ:ℂ):
    let Q:=ActualCenterReducedSpectrum N k τ Y
    letI:Finite (Quotient (activeWeylSetoid N k τ Y)):=finite_original_active_Weyl_spectrum N k τ ny B
    letI:Fintype Q:=Fintype.ofFinite _
    actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ=
      ∑q:Q,if actualCenterReducedDeterminantLabel a q=ρ then actualCenterReducedWeightedWeight g n Bn ny B H q else 0:=by
  let G:=rootsOfUnity k ℂ
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let Q:=ActualCenterReducedSpectrum N k τ Y
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype X:=Fintype.ofFinite _
  letI:Fintype Q:=Fintype.ofFinite _
  letI (b:Q):Fintype (MulAction.orbit G b.out):=Fintype.ofFinite _
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let D:X→ℂ:=actualNormalizedRelativeDet a
  let f:X→ℂ:=fun o=>(if D o=ρ then 1 else 0)*w o
  let e:=MulAction.selfEquivSigmaOrbits G X
  unfold actualDeterminantSectorIndex actualAllGenusInsertedIndex
  change (∑o:X,f o)=∑q:Q,if actualCenterReducedDeterminantLabel a q=ρ then actualCenterReducedWeightedWeight g n Bn ny B H q else 0
  calc
    _=(∑p:Σ b:Q,MulAction.orbit G b.out,f p.2.val):=(Equiv.sum_comp e.symm f).symm
    _=∑b:Q,∑p:MulAction.orbit G b.out,f p.val:=Fintype.sum_sigma _
    _=_:=by
      apply sum_congr rfl
      intro q _
      have F(p:MulAction.orbit G q.out):f p.val=f q.out:=by
        obtain ⟨b,bh⟩:=p.property
        have W:w p.val=w q.out:=actual_center_block_weights g n Bn ny B H q.out p
        have E:D p.val=D q.out:=by
          change actualNormalizedRelativeDet a p.val=actualNormalizedRelativeDet a q.out
          rw [←bh]
          unfold actualNormalizedRelativeDet
          rw [actual_orbital_relative_det_center]
        unfold f
        rw [E,W]
      rw [sum_congr rfl (fun p _=>F p),sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
        actual_center_reduced_det_label_out]
      have P:(Quotient.mk _ q.out:Q)=q:=Quotient.out_eq' _
      have W:actualCenterReducedWeightedWeight g n Bn ny B H q=
          (Nat.card (MulAction.orbit G q.out):ℂ)*w q.out:=by
        calc
          _=actualCenterReducedWeightedWeight g n Bn ny B H (Quotient.mk _ q.out):=
            congrArg (actualCenterReducedWeightedWeight g n Bn ny B H) P.symm
          _=_:=rfl
      rw [W]
      unfold f D
      split_ifs <;>simp

theorem actual_primitive_det_sector_center_reduced_exact_factor(hk:0<k)(A:a^k=τ)
    {ρ:ℂ}(P:IsPrimitiveRoot ρ k)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑b:Fin 4,n b=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors):
    let Q:=ActualCenterReducedSpectrum N k τ Y
    letI:Finite (Quotient (activeWeylSetoid N k τ Y)):=finite_original_active_Weyl_spectrum N k τ ny B
    letI:Fintype Q:=Fintype.ofFinite _
    actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ=
      (k:ℂ)*(∑q:Q,if actualCenterReducedDeterminantLabel a q=ρ then actualCenterReducedWeight g n Bn ny B H q else 0):=by
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let Q:=ActualCenterReducedSpectrum N k τ Y
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype Q:=Fintype.ofFinite _
  rw [actual_center_reduced_det_sector_multiplicity_weighted]
  dsimp only
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  by_cases E:actualCenterReducedDeterminantLabel a q=ρ
  · rw [if_pos E,if_pos E,actualCenterReducedWeightedWeight]
    have F:actualNormalizedRelativeDet a q.out=ρ:=(actual_center_reduced_det_label_out a q).symm.trans E
    have H:IsPrimitiveRoot (actualNormalizedRelativeDet a q.out) k:=F.symm ▸ P
    have C:=actual_primitive_det_center_block_count hk A q.out H
    have J:(Quotient.mk _ q.out:Q)=q:=Quotient.out_eq' _
    have M:actualCenterReducedMultiplicity q=k:=by
      rw [←J]
      exact C
    rw [M]
  · rw [if_neg E,if_neg E,mul_zero]

#print axioms actual_center_reduced_det_sector_multiplicity_weighted
#print axioms actual_primitive_det_sector_center_reduced_exact_factor
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
