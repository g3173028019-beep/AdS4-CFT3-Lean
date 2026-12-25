import AdS4CFT3.D4FluxActualJointChargeRecurrence
import AdS4CFT3.D4FluxActualSignedShellMultiplicity
import AdS4CFT3.D4FluxActualSignedChargedFischer

/-! # Exact charge-sensitive signed joint rank recursion for the actual KK curl tower

Use the true signed Fischer equivalence and the signed harmonic
rank given by the projected finite Hodge shell trace. At level
zero the entire homogeneous grade-four kernel is joint; at
level one the double differential vanishes. For n≥2 subtract
the common grade-five first derivative image and the opposite
helicity joint rank in degree n−2. Thus this gives an exact
computable rank of the physical signed Hopf sectors at every
degree, rather than relying on the usual SO(8) branching rule.
The real angular lens rank is subsequently the finite residue
sum of these individual signed ranks. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSignedJointChargeRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open D4FluxActualAmbientExteriorForms (actual)
open D4FluxActualClosedMiddleFormSplit (middle signed signed_mem)
open D4FluxActualSignedChargeDecomposition (signedCharge)
open D4FluxActualSignedChargedFischer (SJoint SHarm SDouble eigen signedFischer signedFirstEquiv)
open D4FluxActualSignedShellMultiplicity (SShell signed_harmonic_rank_add signed_harmonic_small actual_signed_shell_trace)
open D4FluxActualJointChargeRecurrence (jointRank)
open D4FluxActualChargedFischerSplit (Joint)
open D4FluxActualChargedHarmonicRank (charged charged_finite)
open D4FluxActualClosedFormBoundaryRanks (closed_degree_zero degree_one_dc)
open D4FluxAmbientMixedHarmonicLift (mixedScale_nonzero)
open D4FluxActualFormHomogeneousShellRank (closed_finite)

def physicalRank (n:ℕ) (h:Bool) (q:ℤ):ℕ:=Module.finrank ℂ (signedCharge n h q)
def homogeneousRank (n:ℕ) (h:Bool) (q:ℤ):ℕ:=Module.finrank ℂ (SShell n h q)
def signedHarmRank (n:ℕ) (h:Bool) (q:ℤ):ℕ:=Module.finrank ℂ (SHarm (n:ℂ) h q)
theorem joint_sign_eq (n:ℕ) (h:Bool) (q:ℤ):SJoint (n:ℂ) h q=signedCharge n h q:=by
  ext T
  change (T∈middle n∧T∈D4FluxActualFormHopfGenerator.charge q)∧
    T∈LinearMap.ker (D4FluxActualAmbientHodgeStar.hodge-
      D4FluxActualClosedMiddleFormSplit.eps h • LinearMap.id)↔
    (T∈middle n∧T∈LinearMap.ker (D4FluxActualAmbientHodgeStar.hodge-
      D4FluxActualClosedMiddleFormSplit.eps h • LinearMap.id))∧T∈D4FluxActualFormHopfGenerator.charge q
  tauto
local instance sjointFree (n:ℕ) (h:Bool) (q:ℤ):Module.Free ℂ (SJoint (n:ℂ) h q):=
  Module.Free.of_divisionRing ℂ (↥(SJoint (n:ℂ) h q))
local instance sjointFinite (n:ℕ) (h:Bool) (q:ℤ):Module.Finite ℂ (SJoint (n:ℂ) h q):=by
  letI:Module.Finite ℂ (D4FluxAmbientTangentialHarmonicFormLift.closedCoclosed actual (n:ℂ) 4):=closed_finite n 4
  letI:Module.Finite ℂ (Joint (n:ℂ) 4 q):=charged_finite _ _
  exact Submodule.finiteDimensional_of_le inf_le_left
local instance jointFree (n p:ℕ) (q:ℤ):Module.Free ℂ (Joint (n:ℂ) (p:ℂ) q):=
  Module.Free.of_divisionRing ℂ (↥(Joint (n:ℂ) (p:ℂ) q))
theorem signedHarm_add (n:ℕ) (h:Bool) (q:ℤ):
    signedHarmRank (n+2) h q+homogeneousRank n h q=homogeneousRank (n+2) h q:=
  signed_harmonic_rank_add n h q
theorem signedHarm_small (n:ℕ) (h:Bool) (q:ℤ) (hn:n < 2):
    signedHarmRank n h q=homogeneousRank n h q:=
  signed_harmonic_small n h q hn
theorem physical_initial (h:Bool) (q:ℤ):physicalRank 0 h q=homogeneousRank 0 h q:=by
  unfold physicalRank homogeneousRank
  rw [←joint_sign_eq]
  change Module.finrank ℂ (eigen (charged (D4FluxAmbientTangentialHarmonicFormLift.closedCoclosed actual 0 4) q) h)=
    Module.finrank ℂ (eigen (charged (D4FluxAmbientTangentialHarmonicFormLift.homogeneous actual 0 4) q) h)
  have E:=closed_degree_zero 4
  norm_num at E
  rw [E]
theorem physical_first (h:Bool) (q:ℤ):
    signedHarmRank 1 h q=physicalRank 1 h q+jointRank 0 5 q:=by
  have E:=(signedFirstEquiv 1 h q (by norm_num)).finrank_eq
  have DC:SDouble 1 h q=SHarm 1 h q:=by
    change eigen (charged (D4FluxAmbientFormExactDCSplit.dcKernel actual 1 4) q) h=
      eigen (charged (D4FluxAmbientHarmonicFormSpaces.harmonic actual 1 4) q) h
    have E:=degree_one_dc 4
    norm_num at E
    rw [E]
  rw [DC,show (1:ℂ)-1=0 by norm_num] at E
  change Module.finrank ℂ (SHarm ((1:ℕ):ℂ) h q)=Module.finrank ℂ
    (SJoint ((1:ℕ):ℂ) h q×Joint ((0:ℕ):ℂ) ((5:ℕ):ℂ) q) at E
  rw [Module.finrank_prod,joint_sign_eq] at E
  exact E
theorem physical_second (m:ℕ) (h:Bool) (q:ℤ):
    signedHarmRank (m+2) h q=physicalRank (m+2) h q+jointRank (m+1) 5 q+
      physicalRank m (!h) q:=by
  have hm:(m:ℂ)+4≠0:=by exact_mod_cast (show m+4≠0 by omega)
  have hn:(m:ℂ)+2+4≠0:=by exact_mod_cast (show m+2+4≠0 by omega)
  have E:=(signedFischer (m:ℂ) h q hm (mixedScale_nonzero m 4 (by decide) (by decide)) hn).finrank_eq
  rw [show (m:ℂ)+2-1=((m+1:ℕ):ℂ) by push_cast;ring,
    show (m:ℂ)+2=((m+2:ℕ):ℂ) by push_cast;ring] at E
  change Module.finrank ℂ (SHarm ((m+2:ℕ):ℂ) h q)=Module.finrank ℂ
    ((SJoint ((m+2:ℕ):ℂ) h q×Joint ((m+1:ℕ):ℂ) ((5:ℕ):ℂ) q)×SJoint (m:ℂ) (!h) q) at E
  rw [Module.finrank_prod,Module.finrank_prod,joint_sign_eq,joint_sign_eq] at E
  exact E
theorem physical_rank_unique (q:ℤ) (candidate:ℕ→Bool→ℕ)
    (h0:∀h,candidate 0 h=homogeneousRank 0 h q)
    (h1:∀h,signedHarmRank 1 h q=candidate 1 h+jointRank 0 5 q)
    (h2:∀m h,signedHarmRank (m+2) h q=candidate (m+2) h+jointRank (m+1) 5 q+candidate m (!h)):
    ∀n h,physicalRank n h q=candidate n h:=by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n IH=>
    intro h
    rcases n with _|n
    · rw [physical_initial,h0]
    · rcases n with _|m
      · have E:=physical_first h q
        have F:=h1 h
        change physicalRank 1 h q=candidate 1 h
        omega
      · have E:=physical_second m h q
        have F:=h2 m h
        rw [IH m (by omega) (!h)] at E
        change physicalRank (m+2) h q=candidate (m+2) h
        omega
end D4FluxActualSignedJointChargeRank
#print axioms AdS4CFT3.D4FluxActualSignedJointChargeRank.physical_second
#print axioms AdS4CFT3.D4FluxActualSignedJointChargeRank.physical_rank_unique
