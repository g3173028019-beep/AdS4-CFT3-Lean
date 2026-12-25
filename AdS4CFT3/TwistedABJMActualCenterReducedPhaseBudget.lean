import AdS4CFT3.TwistedABJMActualCenterReducedWeightedReality
import AdS4CFT3.TwistedABJMActualCenterFixedPhaseBudget
/-! # Exact physical nonfixed-sector budget after center reduction

The sufficient phase-gap mechanism uses the *total*
absolute weight of genuinely nonfixed anti center blocks.
Compute it directly on the center quotient, not on an
overcounted set of compensating center phases: each
block receives its true multiplicity, including stabilizers.
The budget is independent of which k-th root ell is
used to compensate the antiunitary exchange. This
identifies the exact finite observable whose large-rank
fraction in the full absolute budget remains to be bounded. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex
variable {N k:ℕ}{τ ell:ℂ}{Y H:Flavors}

theorem actual_nonfixed_center_budget_compensation_independent(hk:0<k){ell':ℂ}
    (T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)(nell':ell'≠0)(L':ell'^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(H:Flavors)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    actualNonfixedCenterAbsoluteBudget (N:=N) T nell L U B H g n Bn=
      actualNonfixedCenterAbsoluteBudget (N:=N) T nell' L' U B H g n Bn:=by
  unfold actualNonfixedCenterAbsoluteBudget
  apply sum_congr rfl
  intro o _
  have Q:actualAntiCenterFixed T nell L U B o↔actualAntiCenterFixed T nell' L' U B o:=by
    rw [actual_anti_center_fixed_iff_reduced_fixed hk T nell L U B o,
      actual_anti_center_fixed_iff_reduced_fixed hk T nell' L' U B o,
      actual_center_reduced_anti_compensation_independent hk T nell L nell' L' U B]
  rw [show actualAntiCenterFixed T nell L U B o=actualAntiCenterFixed T nell' L' U B o from propext Q]

theorem actual_nonfixed_center_budget_exact_center_reduced(hk:0<k)
    (T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)(U:∀a,‖Y a‖=1)(B:balanced Y)(H:Flavors)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    letI:Finite (Quotient (activeWeylSetoid N k τ Y)):=finite_original_active_Weyl_spectrum N k τ (unit_chemical_ne_zero U) B
    letI:Fintype (ActualCenterReducedSpectrum N k τ Y):=Fintype.ofFinite _
    actualNonfixedCenterAbsoluteBudget (N:=N) T nell L U B H g n Bn=
      ∑q:ActualCenterReducedSpectrum N k τ Y,if actualCenterReducedAnti hk T nell L U B q=q then 0
        else ‖actualCenterReducedWeightedWeight g n Bn (unit_chemical_ne_zero U) B H q‖:=by
  let ny:=unit_chemical_ne_zero U
  let G:=rootsOfUnity k ℂ
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let Q:=ActualCenterReducedSpectrum N k τ Y
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype X:=Fintype.ofFinite _
  letI:Fintype Q:=Fintype.ofFinite _
  letI (q:Q):Fintype (MulAction.orbit G q.out):=Fintype.ofFinite _
  let W:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let f:X→ℝ:=fun o=>if actualAntiCenterFixed T nell L U B o then 0 else ‖W o‖
  let e:=MulAction.selfEquivSigmaOrbits G X
  unfold actualNonfixedCenterAbsoluteBudget
  change (∑o:X,f o)=_
  calc
    _=(∑p:Σ q:Q,MulAction.orbit G q.out,f p.2.val):=(Equiv.sum_comp e.symm f).symm
    _=∑q:Q,∑p:MulAction.orbit G q.out,f p.val:=Fintype.sum_sigma _
    _=_:=by
      apply sum_congr rfl
      intro q _
      have E:(Quotient.mk _ q.out:Q)=q:=Quotient.out_eq' _
      have fixed(p:MulAction.orbit G q.out):
          actualAntiCenterFixed T nell L U B p.val↔actualCenterReducedAnti hk T nell L U B q=q:=by
        rw [actual_anti_center_fixed_iff_reduced_fixed hk T nell L U B p.val]
        have A:(Quotient.mk _ p.val:Q)=q:=(Quotient.sound p.property).trans E
        rw [A]
      have Wq:actualCenterReducedWeightedWeight g n Bn ny B H q=
          (Nat.card (MulAction.orbit G q.out):ℂ)*W q.out:=by
        calc
          _=actualCenterReducedWeightedWeight g n Bn ny B H (Quotient.mk _ q.out):=
            congrArg (actualCenterReducedWeightedWeight g n Bn ny B H) E.symm
          _=_:=rfl
      by_cases F:actualCenterReducedAnti hk T nell L U B q=q
      · rw [if_pos F]
        apply sum_eq_zero
        intro p _
        exact if_pos ((fixed p).mpr F)
      · rw [if_neg F]
        have A(p:MulAction.orbit G q.out):f p.val=‖W q.out‖:=by
          unfold f
          rw [if_neg (fun h=>F ((fixed p).mp h))]
          exact congrArg norm (actual_center_block_weights g n Bn ny B H q.out p)
        rw [Wq,norm_mul,Complex.norm_natCast,Nat.card_eq_fintype_card]
        simp only [A,sum_const,card_univ,nsmul_eq_mul]

#print axioms actual_nonfixed_center_budget_compensation_independent
#print axioms actual_nonfixed_center_budget_exact_center_reduced
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
