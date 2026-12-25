import AdS4CFT3.MellinOddMixedMeasure
/-! # Nontrivial three-channel tree–loop optical check at twist seven

Three separately projected 2233, 2255 and 2277 Einstein vertices and
independently inverted contact OPEs exhaust the measured one-loop scalar
coefficient. The detector-resolved weights are kept, rather than only the
common sum. No one-loop information is used to infer the tree values. -/
namespace AdS4CFT3.MellinOddMixedThreeCharge
open Finset
open MellinOddMixedMeasure (row moment x)
open MellinOddGravityBlock (head block)
open MellinOddGravityJetQ (Q)
open MellinOddGravitySpectrum (solve)
noncomputable section
set_option maxHeartbeats 2400000
theorem first:solve 0 0 0=1 ∧ solve 0 0 1=5/3 ∧ solve 0 1 0=95/39:=
  ⟨MellinOddGravitySpectrum.finite_rows.1,MellinOddGravitySpectrum.finite_rows.2.1,MellinOddGravitySpectrum.finite_rows.2.2.1⟩
theorem spin4:solve 0 0 2=9/5:=by
  rw [solve];simp only [Fin.sum_univ_zero,sub_zero,Fin.sum_univ_two,Fin.val_zero,Fin.val_one,first.1,first.2.1]
  decide +kernel
theorem spin2:solve 0 1 1=1475/306:=by
  rw [solve]
  simp only [Fin.sum_univ_one,Fin.val_zero,Nat.sub_zero]
  change (head 0 0 0*Q 0 1 2-(∑j:Fin 3,solve 0 0 j*block 0 0 (2*j) 1 2)-
       solve 0 1 0*block 0 1 0 0 2)/head 0 1 2=_
  rw [Fin.sum_univ_succ,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_succ,Nat.reduceAdd,Nat.reduceMul,first.1,first.2.1,first.2.2,spin4]
  decide +kernel
theorem spin0:solve 0 2 0=3634/765:=by
  rw [solve];simp only [Fin.sum_univ_zero,sub_zero,Fin.sum_univ_two,Fin.val_zero,Fin.val_one]
  change (head 0 0 0*Q 0 2 0-((∑j:Fin 3,solve 0 0 j*block 0 0 (2*j) 2 0)+
       (∑j:Fin 2,solve 0 1 j*block 0 1 (2*j) 1 0)))/head 0 2 0=_
  rw [Fin.sum_univ_succ (f:=fun j:Fin 3=>_),Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_succ,Nat.reduceAdd,Nat.reduceMul,first.1,first.2.1,first.2.2,spin4,spin2]
  decide +kernel
def loop (m:ℕ):ℚ:=MellinOddMixedRatio.Q m
theorem masses:row 2 0/loop 2=1817/81792 ∧ row 2 1/loop 2=4375/20448 ∧ row 2 2/loop 2=20825/27264:=by
  unfold row;norm_num only [Nat.reduceSub,spin0,MellinOddGravityFirstExcited.rational,MellinOddGravityFirstExcited.zero]
  decide +kernel
theorem at_zero:row 0 0=loop 0:=by unfold row;rw [MellinOddGravityFirstExcited.zero];decide +kernel
theorem at_one:row 1 0/loop 1=57/512 ∧ row 1 1/loop 1=455/512:=by
  unfold row;norm_num only [Nat.reduceSub,first.2.2,MellinOddGravityFirstExcited.zero];decide +kernel
theorem obs (h:ℝ→ℝ):MellinOddMixedMeasure.physical 2 h=
    2*MellinOddMixedInversion.mixed 2*(1817/81792*h (1/2)+4375/20448*h (3/4)+20825/27264*h 1):=by
  have h0:loop 2≠0:=by decide +kernel
  have r0:row 2 0=(1817/81792)*loop 2:=(div_eq_iff h0).mp masses.1
  have r1:row 2 1=(4375/20448)*loop 2:=(div_eq_iff h0).mp masses.2.1
  have r2:row 2 2=(20825/27264)*loop 2:=(div_eq_iff h0).mp masses.2.2
  rw [MellinOddMixedMeasure.all,MellinOddMixedRatio.normalized];unfold MellinOddMixedMeasure.observe
  norm_num [Finset.sum_range_succ,x,r0,r1,r2,loop];ring
theorem three_channel:moment 2 0=loop 2 ∧ moment 2 2/loop 2=72773/81792:=by
  have h0:loop 2≠0:=by decide +kernel
  have r0:row 2 0=(1817/81792)*loop 2:=(div_eq_iff h0).mp masses.1
  have r1:row 2 1=(4375/20448)*loop 2:=(div_eq_iff h0).mp masses.2.1
  have r2:row 2 2=(20825/27264)*loop 2:=(div_eq_iff h0).mp masses.2.2
  norm_num [moment,Finset.sum_range_succ,x,r0,r1,r2];constructor <;> field_simp [h0] <;>ring
#print axioms spin0
#print axioms obs
#print axioms three_channel
end
end AdS4CFT3.MellinOddMixedThreeCharge
