import AdS4CFT3.TwistedABJMActualChargedWilsonBlockSupport
import AdS4CFT3.TwistedABJMActualCenterReducedWeightedReality
import AdS4CFT3.TwistedABJMActualNeutralWilsonPairing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
/-! # True center-charge Hilbert-space-of-functions dimension at finite rank

The localized charge-q observable subspace consists of equivariant
functions on the actual active Weyl spectrum, as realized by genuine
signed Wilson polynomials. Restriction to representatives of compatible
center blocks is an exact complex linear equivalence. Thus its finite
dimension counts compatible true center blocks, including nonfree
actions. This is the dimension of the finite protected localization
function algebra's charge space, not a count of all physical CFT states.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualCenterChargedFunctions(q:ℤ):Submodule ℂ (ActualTraceOrbit N k τ Y→ℂ) where
  carrier:={F|actualCenterObservableHasCharge q F}
  zero_mem':=by intro b o;simp
  add_mem':=by
    intro F G hF hG b o
    change F (b•o)+G (b•o)=(b.val:ℂ)^q*(F o+G o)
    rw [hF b o,hG b o,mul_add]
  smul_mem':=by
    intro c F hF b o
    change c*F (b•o)=(b.val:ℂ)^q*(c*F o)
    rw [hF b o]
    ring

abbrev ActualCompatibleCenterBlocks(N k:ℕ)(τ:ℂ)(Y:Flavors)(q:ℤ):=
  {b:ActualCenterReducedSpectrum N k τ Y//actualCenterChargeCompatible q b.out}

theorem actual_center_orbit_of_class_out(o:ActualTraceOrbit N k τ Y):
    o∈MulAction.orbit (rootsOfUnity k ℂ) (actualCenterClass o).out:=by
  have E:actualCenterClass o=actualCenterClass (actualCenterClass o).out:=
    (Quotient.out_eq' _).symm
  exact Quotient.exact E

def actualChargedBlockRestriction(q:ℤ):
    actualCenterChargedFunctions (N:=N) (k:=k) (τ:=τ) (Y:=Y) q→ₗ[ℂ]
      (ActualCompatibleCenterBlocks N k τ Y q→ℂ) where
  toFun F b:=F.val b.val.out
  map_add' F G:=by funext b;rfl
  map_smul' c F:=by funext b;rfl

theorem actual_charged_block_restriction_injective(q:ℤ):
    Function.Injective (actualChargedBlockRestriction (N:=N) (k:=k) (τ:=τ) (Y:=Y) q):=by
  intro F G E
  apply Subtype.ext
  funext o
  let b:=actualCenterClass o
  obtain ⟨c,C⟩:=actual_center_orbit_of_class_out o
  dsimp only at C
  change c•b.out=o at C
  have hF:actualCenterObservableHasCharge q F.val:=F.property
  have hG:actualCenterObservableHasCharge q G.val:=G.property
  rw [←C,hF c b.out,hG c b.out]
  congr 1
  by_cases h:actualCenterChargeCompatible q b.out
  · exact congrFun E (⟨b,h⟩:ActualCompatibleCenterBlocks N k τ Y q)
  · unfold actualCenterChargeCompatible at h
    push_neg at h
    obtain ⟨s,S,D⟩:=h
    rw [actual_charged_wilson_incompatible_stabilizer_zero q F.val hF b.out s S D,
      actual_charged_wilson_incompatible_stabilizer_zero q G.val hG b.out s S D]

theorem actual_charged_block_restriction_surjective(ny:∀b,Y b≠0)(B:balanced Y)(q:ℤ):
    Function.Surjective (actualChargedBlockRestriction (N:=N) (k:=k) (τ:=τ) (Y:=Y) q):=by
  let X:=ActualTraceOrbit N k τ Y
  let Q:=ActualCompatibleCenterBlocks N k τ Y q
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype Q:=Fintype.ofFinite _
  intro f
  let G:X→ℂ:=fun o=>∑b:Q,f b*actualChargeBlockObservable q b.val.out o
  have GC:actualCenterObservableHasCharge q G:=by
    intro c o
    change (∑b:Q,f b*actualChargeBlockObservable q b.val.out (c•o))=
      (c.val:ℂ)^q*(∑b:Q,f b*actualChargeBlockObservable q b.val.out o)
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    rw [actual_charge_block_observable_has_charge q b.val.out b.property c o]
    ring
  refine ⟨⟨G,GC⟩,?_⟩
  funext b
  change (∑c:Q,f c*actualChargeBlockObservable q c.val.out b.val.out)=f b
  rw [sum_eq_single b]
  · rw [actual_charge_block_observable_at_representative q b.val.out b.property,mul_one]
  · intro c _ ne
    have S:b.val.out∉MulAction.orbit (rootsOfUnity k ℂ) c.val.out:=by
      intro E
      have T:actualCenterClass b.val.out=actualCenterClass c.val.out:=Quotient.sound E
      rw [show actualCenterClass b.val.out=b.val from Quotient.out_eq' _,
        show actualCenterClass c.val.out=c.val from Quotient.out_eq' _] at T
      exact ne (Subtype.ext T.symm)
    rw [actualChargeBlockObservable,dif_neg S,mul_zero]
  · intro E
    exact False.elim (E (mem_univ _))

def actualChargedBlockLinearEquiv(ny:∀b,Y b≠0)(B:balanced Y)(q:ℤ):
    actualCenterChargedFunctions (N:=N) (k:=k) (τ:=τ) (Y:=Y) q≃ₗ[ℂ]
      (ActualCompatibleCenterBlocks N k τ Y q→ℂ):=
  LinearEquiv.ofBijective (actualChargedBlockRestriction q)
    ⟨actual_charged_block_restriction_injective q,
      actual_charged_block_restriction_surjective ny B q⟩

theorem actual_charged_wilson_dimension(ny:∀b,Y b≠0)(B:balanced Y)(q:ℤ):
    Module.finrank ℂ (actualCenterChargedFunctions (N:=N) (k:=k) (τ:=τ) (Y:=Y) q)=
      Nat.card (ActualCompatibleCenterBlocks N k τ Y q):=by
  letI:Finite (ActualTraceOrbit N k τ Y):=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype (ActualCompatibleCenterBlocks N k τ Y q):=Fintype.ofFinite _
  rw [(actualChargedBlockLinearEquiv (N:=N) (k:=k) (τ:=τ) ny B q).finrank_eq,
    Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]

#print axioms actualChargedBlockLinearEquiv
#print axioms actual_charged_wilson_dimension
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
