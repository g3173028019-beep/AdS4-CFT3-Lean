import AdS4CFT3.D4FluxActualFormCartanSignedTraceArithmetic
import AdS4CFT3.D4FluxActualFormCartanSignedFirstFischer
import AdS4CFT3.D4FluxActualFormCartanJointRank

/-! # Exact full-Cartan signed middle joint-form multiplicity

The independently counted signed harmonic shell, combined
with the genuine signed four-weight Fischer decomposition,
determines both actual joint middle-form Hodge ranks at
every degree. The first derivative image is the same
degree-(n−1), grade-five actual joint space, and the
second-order term is the opposite Hodge sign two degrees
below. This is the actual helicity-sensitive recurrence
for the genuine compact coexact curl sectors with
complete four-dimensional Cartan charge.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanSignedJointRank
open D4FluxActualFormCartanSignedTraceArithmetic
  (signedShellMultiplicity signedHarmMultiplicity exact_signed_shell_multiplicity exact_signed_harm_multiplicity)
open D4FluxActualFormCartanSignedDoubleFischer (SHarm SDouble SJoint)
open D4FluxActualFormCartanSignedFirstFischer (true_signed_Cartan_first_fischer true_signed_Cartan_fischer)
open D4FluxActualFormCartanDoubleFischer (Joint)
open D4FluxActualFormCartanJointRank (jointCartanRank jointCartanMultiplicity exact_joint_cartan_rank)
open D4FluxActualClosedFormBoundaryRanks (closed_degree_zero degree_one_dc)
open D4FluxAmbientMixedHarmonicLift (mixedScale_nonzero)
open D4FluxActualFormCartanSignedShellRank (SignedCartanShell)
open D4FluxActualFormCartanSignedHarmonicRank (SignedCartanHarm)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def signedJointCartanRank (n:ℕ) (h:Bool) (q:Fin 4→ℤ):ℕ:=Module.finrank ℂ (SJoint (n:ℂ) h q)

theorem signed_cartan_initial (h:Bool) (q:Fin 4→ℤ):
    signedJointCartanRank 0 h q=signedShellMultiplicity 0 h q:=by
  unfold signedJointCartanRank SJoint Joint
  rw [Nat.cast_zero,closed_degree_zero]
  exact exact_signed_shell_multiplicity 0 h q

theorem signed_cartan_first (h:Bool) (q:Fin 4→ℤ):
    signedHarmMultiplicity 1 h q=signedJointCartanRank 1 h q+jointCartanRank 0 5 q:=by
  have E:=(true_signed_Cartan_first_fischer 1 h q (by norm_num)).finrank_eq
  have H:SDouble 1 h q=SHarm 1 h q:=by unfold SDouble SHarm;rw [degree_one_dc]
  rw [H,show (1:ℂ)-1=0 by norm_num] at E
  change Module.finrank ℂ (SignedCartanHarm 1 h q)=Module.finrank ℂ
    (SJoint ((1:ℕ):ℂ) h q×Joint ((0:ℕ):ℂ) ((5:ℕ):ℂ) q) at E
  rw [Module.finrank_prod,exact_signed_harm_multiplicity] at E
  exact E

theorem signed_cartan_second (m:ℕ) (h:Bool) (q:Fin 4→ℤ):
    signedHarmMultiplicity (m+2) h q=signedJointCartanRank (m+2) h q+jointCartanRank (m+1) 5 q+
      signedJointCartanRank m (!h) q:=by
  have hm:(m:ℂ)+4≠0:=by exact_mod_cast (show m+4≠0 by omega)
  have hn:(m:ℂ)+2+4≠0:=by exact_mod_cast (show m+2+4≠0 by omega)
  have E:=(true_signed_Cartan_fischer (m:ℂ) h q hm (mixedScale_nonzero m 4 (by decide) (by decide)) hn).finrank_eq
  rw [show (m:ℂ)+2-1=((m+1:ℕ):ℂ) by push_cast;ring,
    show (m:ℂ)+2=((m+2:ℕ):ℂ) by push_cast;ring] at E
  change Module.finrank ℂ (SignedCartanHarm (m+2) h q)=Module.finrank ℂ
    ((SJoint ((m+2:ℕ):ℂ) h q×Joint ((m+1:ℕ):ℂ) ((5:ℕ):ℂ) q)×SJoint (m:ℂ) (!h) q) at E
  rw [Module.finrank_prod,Module.finrank_prod,exact_signed_harm_multiplicity] at E
  exact E

def signedJointCartanMultiplicity (q:Fin 4→ℤ):ℕ→Bool→ℕ
  | 0,h=>signedShellMultiplicity 0 h q
  | 1,h=>signedHarmMultiplicity 1 h q-jointCartanMultiplicity q 0 5
  | m+2,h=>signedHarmMultiplicity (m+2) h q-
      (jointCartanMultiplicity q (m+1) 5+signedJointCartanMultiplicity q m (!h))

theorem exact_signed_joint_cartan_rank (n:ℕ) (h:Bool) (q:Fin 4→ℤ):
    signedJointCartanRank n h q=signedJointCartanMultiplicity q n h:=by
  induction n using Nat.strong_induction_on generalizing h with
  | ind n IH=>
    rcases n with _|n
    · exact signed_cartan_initial h q
    · rcases n with _|m
      · have E:=signed_cartan_first h q
        rw [exact_joint_cartan_rank q 0 5 (by decide)] at E
        change signedJointCartanRank 1 h q=signedHarmMultiplicity 1 h q-jointCartanMultiplicity q 0 5
        omega
      · have E:=signed_cartan_second m h q
        rw [exact_joint_cartan_rank q (m+1) 5 (by decide),IH m (by omega) (!h)] at E
        change signedJointCartanRank (m+2) h q=signedHarmMultiplicity (m+2) h q-
          (jointCartanMultiplicity q (m+1) 5+signedJointCartanMultiplicity q m (!h))
        omega

end D4FluxActualFormCartanSignedJointRank
#print axioms AdS4CFT3.D4FluxActualFormCartanSignedJointRank.exact_signed_joint_cartan_rank
