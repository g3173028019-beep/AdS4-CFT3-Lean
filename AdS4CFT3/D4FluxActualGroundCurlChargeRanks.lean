import AdS4CFT3.D4FluxActualFirstChargeArithmetic
import AdS4CFT3.D4FluxActualSignedJointChargeRank

/-! # Exact true ground three-form curl charge distributions

The n=0 ambient grade-four polynomial shell is itself
the actual closed/coclosed kernel. The Hodge projection
therefore gives its complete actual physical angular
charge ranks by the genuine null exterior trace.

There are 36 null exterior middle labels at charge zero,
with actual Hodge trace +6. At q=±2 there are 16 each,
trace −4; at q=±4 there is one each, Hodge trace +1.
Odd charges are absent. Hence the outward-complex
orientation physical negative curl branch counts 15 at
zero, 10 at each ±2 and none at ±4; positive curl counts
21,6,1 respectively. Both sum to 35. The light FR
pseudoscalar branch uses the negative curl sign, and its
ordinary lens quotient has exactly 15 at every k>2,
including k=4 (where positive curl does have an extra
top exterior charge).
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualGroundCurlChargeRanks
open D4FluxActualSignedShellMultiplicity (SShell actual_signed_shell_trace)
open D4FluxActualSignedJointChargeRank (physicalRank homogeneousRank physical_initial)
open D4FluxActualDegreeOneChargeLabels (ConstantLabel constantEquiv constant_card)
open D4FluxActualFirstChargeArithmetic (constantConcrete_card constantTrace constantConcrete_trace)
open D4FluxActualNullHodgeDiagonalFormula (diagonalInt actual_shell_integer_trace)
open D4FluxActualClosedMiddleFormSplit (eps)
open D4FluxActualSignedChargeDecomposition (signedCharge chargeWindow)
open D4FluxActualDeckSignedRank (lensAngularLayer ordinary_lens_rank)
open D4FluxActualNullFormGradedShell (ShellLabel)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

def groundCard (q:ℤ):ℕ:=if q=0 then 36 else if q=2∨q= -2 then 16 else if q=4∨q= -4 then 1 else 0
def groundTrace (q:ℤ):ℤ:=if q=0 then 6 else if q=2∨q= -2 then -4 else if q=4∨q= -4 then 1 else 0

theorem concrete_card (q:ℤ) (hq:|q|≤4):Fintype.card (ConstantLabel 4 q)=groundCard q:=by
  obtain ⟨A,B⟩:=abs_le.mp hq
  rw [constantConcrete_card]
  interval_cases q <;>decide

theorem concrete_trace (q:ℤ) (hq:|q|≤4):constantTrace q=groundTrace q:=by
  obtain ⟨A,B⟩:=abs_le.mp hq
  rw [constantConcrete_trace]
  interval_cases q <;>decide

theorem trace_const (q:ℤ):
    (∑i:ShellLabel 0 4 q,diagonalInt i.1.2.1)=constantTrace q:=by
  unfold constantTrace
  symm
  exact Fintype.sum_equiv (constantEquiv 4 q) _ _ (fun _=>rfl)

def fixedRank (h:Bool) (q:ℤ):ℕ:=
  if q=0 then (if h then 21 else 15)
  else if q=2∨q= -2 then (if h then 6 else 10)
  else if q=4∨q= -4 then (if h then 1 else 0) else 0

theorem exact_ground_fixed (h:Bool) (q:ℤ) (hq:|q|≤4):
    physicalRank 0 h q=fixedRank h q:=by
  have E:=actual_signed_shell_trace 0 h q
  have T:=actual_shell_integer_trace 0 q
  rw [D4FluxActualChargedHodgeShellTrace.actual_shell_trace,trace_const,concrete_trace q hq] at T
  rw [constant_card,concrete_card q hq,T] at E
  rw [physical_initial]
  change Module.finrank ℂ (SShell 0 h q)=_
  obtain ⟨a,b⟩:=abs_le.mp hq
  interval_cases q <;>cases h <;>
    norm_num [groundCard,groundTrace,fixedRank,eps] at E ⊢ <;>exact_mod_cast E

theorem exact_ground_deck (h:Bool) (k:ℕ) (hk:0<k):
    Module.finrank ℂ (lensAngularLayer 0 k h 0)=
      (if h then 21 else 15)+(if (k:ℤ)∣2 then (if h then 12 else 20) else 0)+
        (if (k:ℤ)∣4 then (if h then 2 else 0) else 0):=by
  rw [ordinary_lens_rank 0 k h hk]
  unfold chargeWindow
  simp only [Nat.cast_zero,zero_add]
  calc
    _=∑q∈(Finset.Icc (-4:ℤ) 4).filter (fun q=>(k:ℤ)∣q),fixedRank h q:=by
      apply Finset.sum_congr rfl
      intro q hq
      have E:=Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      exact exact_ground_fixed h q (abs_le.mpr E)
    _=_:=by
      rw [Finset.sum_filter]
      have E:(Finset.Icc (-4:ℤ) 4)={-4,-3,-2,-1,0,1,2,3,4}:=by decide
      rw [E]
      by_cases A:(k:ℤ)∣2 <;>by_cases B:(k:ℤ)∣4
      · have A':(k:ℤ)∣(-2):=dvd_neg.mpr A
        have B':(k:ℤ)∣(-4):=dvd_neg.mpr B
        cases h <;>simp [fixedRank,A,B,A',B']
      · have A':(k:ℤ)∣(-2):=dvd_neg.mpr A
        have B':¬(k:ℤ)∣(-4):=fun H=>B (dvd_neg.mp H)
        cases h <;>simp [fixedRank,A,B,A',B']
      · have A':¬(k:ℤ)∣(-2):=fun H=>A (dvd_neg.mp H)
        have B':(k:ℤ)∣(-4):=dvd_neg.mpr B
        cases h <;>simp [fixedRank,A,B,A',B']
      · have A':¬(k:ℤ)∣(-2):=fun H=>A (dvd_neg.mp H)
        have B':¬(k:ℤ)∣(-4):=fun H=>B (dvd_neg.mp H)
        cases h <;>simp [fixedRank,A,B,A',B']

theorem light_ground_large {k:ℕ} (hk:2<k):
    Module.finrank ℂ (lensAngularLayer 0 k false 0)=15:=by
  rw [exact_ground_deck false k (by omega)]
  have E:¬(k:ℤ)∣2:=by
    intro H
    have Q:=Int.le_of_dvd (by norm_num:(0:ℤ)<2) H
    omega
  simp [E]
theorem light_ground_round:Module.finrank ℂ (lensAngularLayer 0 1 false 0)=35:=by
  rw [exact_ground_deck false 1 (by decide)]
  decide
theorem light_ground_central:Module.finrank ℂ (lensAngularLayer 0 2 false 0)=35:=by
  rw [exact_ground_deck false 2 (by decide)]
  decide
end D4FluxActualGroundCurlChargeRanks
#print axioms AdS4CFT3.D4FluxActualGroundCurlChargeRanks.exact_ground_deck
