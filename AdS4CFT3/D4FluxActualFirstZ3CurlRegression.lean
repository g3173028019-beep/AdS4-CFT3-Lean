import AdS4CFT3.D4FluxActualFirstChargeArithmetic
import AdS4CFT3.D4FluxActualSignedJointChargeRank

/-! # Actual first excited three-form curl Z₃ quotient orientation regression

The genuine degree-one charge ±3 middle harmonic shell has
dimension 68 and true Hodge trace −12. Therefore the signed
homogeneous ranks are 28 positive and 40 negative. Each sign
contains exactly the same independent grade-five constant
joint-kernel image of dimension four, by the checked
helicity-sensitive actual first-order Fischer equivalence.
Subtracting gives physical curl ranks 24 and 36 in each of
charges +3 and −3. Charge zero is excluded by the actual
degree-one parity theorem, and all charges lie in [-5,5].
Consequently the ordinary Z₃ quotient has (+5,−5) physical
ranks (48,72), which is a nontrivial orientation-sensitive
check of the complete genuine weak lens spectrum. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualFirstZ3CurlRegression
open D4FluxActualSignedShellMultiplicity (SShell actual_signed_shell_trace)
open D4FluxActualSignedJointChargeRank (physicalRank homogeneousRank signedHarmRank signedHarm_small physical_first)
open D4FluxActualJointChargeRecurrence (jointRank initial)
open D4FluxActualDegreeOneChargeLabels (linear_card constant_card linear_trace)
open D4FluxActualFirstChargeArithmetic (first_card_q3 first_card_qneg3 first_trace_q3 first_trace_qneg3
  five_card_q3 five_card_qneg3)
open D4FluxActualNullHodgeDiagonalFormula (actual_shell_integer_trace)
open D4FluxActualClosedMiddleFormSplit (eps)
open D4FluxActualSignedChargeDecomposition (signedCharge chargeWindow)
open D4FluxActualDeckSignedRank (lensAngularLayer ordinary_lens_rank)
open D4FluxActualCurlExtremalFirstCharge (zero_signed_rank)
theorem signed_shell_q3 (h:Bool):
    Module.finrank ℂ (SShell 1 h 3)=if h then 28 else 40:=by
  have E:=actual_signed_shell_trace 1 h 3
  have T:=actual_shell_integer_trace 1 3
  rw [D4FluxActualChargedHodgeShellTrace.actual_shell_trace] at T
  rw [linear_trace,first_trace_q3] at T
  rw [linear_card,first_card_q3,T] at E
  cases h <;>norm_num [eps] at E ⊢ <;>exact_mod_cast E
theorem signed_shell_qneg3 (h:Bool):
    Module.finrank ℂ (SShell 1 h (-3))=if h then 28 else 40:=by
  have E:=actual_signed_shell_trace 1 h (-3)
  have T:=actual_shell_integer_trace 1 (-3)
  rw [D4FluxActualChargedHodgeShellTrace.actual_shell_trace] at T
  rw [linear_trace,first_trace_qneg3] at T
  rw [linear_card,first_card_qneg3,T] at E
  cases h <;>norm_num [eps] at E ⊢ <;>exact_mod_cast E
theorem physical_q3 (h:Bool):physicalRank 1 h 3=if h then 24 else 36:=by
  have F:=physical_first h 3
  rw [signedHarm_small 1 h 3 (by decide),initial,constant_card,five_card_q3] at F
  have E:=signed_shell_q3 h
  change homogeneousRank 1 h 3=_ at E
  cases h <;>norm_num at E F ⊢ <;>omega
theorem physical_qneg3 (h:Bool):physicalRank 1 h (-3)=if h then 24 else 36:=by
  have F:=physical_first h (-3)
  rw [signedHarm_small 1 h (-3) (by decide),initial,constant_card,five_card_qneg3] at F
  have E:=signed_shell_qneg3 h
  change homogeneousRank 1 h (-3)=_ at E
  cases h <;>norm_num at E F ⊢ <;>omega
theorem z3_residues:(chargeWindow 1).filter (fun q=>(3:ℤ)∣q)={-3,0,3}:=by decide
theorem z3_actual_first_rank (h:Bool):
    Module.finrank ℂ (lensAngularLayer 1 3 h 0)=if h then 48 else 72:=by
  rw [ordinary_lens_rank 1 3 h (by decide)]
  change (∑q∈(chargeWindow 1).filter (fun q=>(3:ℤ)∣q),Module.finrank ℂ (signedCharge 1 h q))=_
  rw [z3_residues,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton,zero_signed_rank]
  change physicalRank 1 h (-3)+(0+physicalRank 1 h 3)=_
  rw [physical_q3,physical_qneg3]
  cases h <;>decide
end D4FluxActualFirstZ3CurlRegression
#print axioms AdS4CFT3.D4FluxActualFirstZ3CurlRegression.z3_actual_first_rank
