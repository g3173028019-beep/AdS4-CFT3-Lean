import AdS4CFT3.TwistedABJMActualChargedWilsonStabilizerDimension
import Mathlib.Data.Nat.Factorization.Basic
/-! # Exact completeness of the center-character Wilson dimensions

The k winding characters can be indexed by q=1,...,k. A genuine
center block with stabilizer size s occurs in exactly k/s of these
charge spaces, namely the multiples of s. By the actual orbit-
stabilizer theorem this is exactly its number of active Weyl
representatives. Summing charged localization dimensions therefore
recovers the full actual active count, including nonfree actions.
This is a complete charge decomposition at finite rank rather than
a substitution of free-center multiplicity for singular strata.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

theorem actual_charged_wilson_dimension_as_block_indicator_sum(hk:0<k)
    (ny:∀b,Y b≠0)(B:balanced Y)(q:ℕ):
    letI:Finite (ActualTraceOrbit N k τ Y):=finite_original_active_Weyl_spectrum N k τ ny B
    letI:Fintype (ActualCenterReducedSpectrum N k τ Y):=Fintype.ofFinite _
    Module.finrank ℂ (actualCenterChargedFunctions (N:=N) (k:=k) (τ:=τ) (Y:=Y) (q:ℤ))=
      ∑b:ActualCenterReducedSpectrum N k τ Y,
        if Nat.card (ActualCenterStabilizer b.out)∣q then 1 else 0:=by
  let Q:=ActualCenterReducedSpectrum N k τ Y
  letI:Finite (ActualTraceOrbit N k τ Y):=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype Q:=Fintype.ofFinite _
  let S:=univ.filter (fun b:Q=>Nat.card (ActualCenterStabilizer b.out)∣q)
  have E(b:Q):actualCenterChargeCompatible q b.out↔b∈S:=by
    rw [actual_center_charge_compatible_iff_stabilizer_dvd hk,Int.natCast_dvd_natCast]
    simp [S]
  let e:ActualCompatibleCenterBlocks N k τ Y q≃S:=
    {toFun:=fun b=>⟨b.val,(E b.val).mp b.property⟩
     invFun:=fun b=>⟨b.val,(E b.val).mpr b.property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  rw [actual_charged_wilson_dimension ny B q,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [←sum_filter]
  change S.card=∑b∈S,(1:ℕ)
  simp

theorem actual_all_center_wilson_character_dimensions_sum(hk:0<k)
    (ny:∀b,Y b≠0)(B:balanced Y):
    (∑j∈range k,Module.finrank ℂ
      (actualCenterChargedFunctions (N:=N) (k:=k) (τ:=τ) (Y:=Y) ((j:ℤ)+1)))=
      actualActiveOrbitCard N k τ Y:=by
  let X:=ActualTraceOrbit N k τ Y
  let Q:=ActualCenterReducedSpectrum N k τ Y
  let G:=rootsOfUnity k ℂ
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype X:=Fintype.ofFinite _
  letI:Fintype Q:=Fintype.ofFinite _
  letI(b:Q):Fintype (MulAction.orbit G b.out):=Fintype.ofFinite _
  have E:=Fintype.card_congr (MulAction.selfEquivSigmaOrbits G X)
  rw [Fintype.card_sigma] at E
  calc
    _=∑j∈range k,∑b:Q,if Nat.card (ActualCenterStabilizer b.out)∣j+1 then 1 else 0:=by
      apply sum_congr rfl
      intro j _
      simpa only [Int.natCast_succ] using
        actual_charged_wilson_dimension_as_block_indicator_sum (N:=N) (k:=k) (τ:=τ) hk ny B (j+1)
    _=∑b:Q,∑j∈range k,if Nat.card (ActualCenterStabilizer b.out)∣j+1 then 1 else 0:=sum_comm
    _=∑b:Q,Fintype.card (MulAction.orbit G b.out):=by
      apply sum_congr rfl
      intro b _
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.card_multiples,
        ←actual_center_block_card_is_level_div_stabilizer hk b.out,Nat.card_eq_fintype_card]
      rfl
    _=_:=by
      unfold actualActiveOrbitCard
      change _=Nat.card X
      rw [Nat.card_eq_fintype_card,E]

#print axioms actual_all_center_wilson_character_dimensions_sum
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
