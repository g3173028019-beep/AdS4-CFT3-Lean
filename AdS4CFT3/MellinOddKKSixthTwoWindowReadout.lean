import AdS4CFT3.MellinOddKKSixthFreshRawMatch
import AdS4CFT3.MellinOddKKSixthFiniteBrackets
/-!
# Two overlapping physical charge windows bracket the true sixth optical cut

The two neighboring seven-bin readouts need not be observed as two
separate 84-moment experiments. Their overlap is nested in Ward depth:
one unshared depth-six triangle and the second seven-bin readout
suffice, giving 112 original real equations on eight external charges.
No amplitudes or scales at other charges are postulated.
-/
namespace AdS4CFT3.MellinOddKKSixthTwoWindowReadout
open Finset
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKSixthPhysicalWindows (Window Inputs Nonzero)
open MellinOddKKSixthFreshRawMatch (Earlier binwise)
open MellinOddKKSixthFiniteBrackets (probe)
open MellinOddKKSixthChargeUnits (observed)
noncomputable section
structure Data (A:ℕ→ℝ) (Y:ℕ→ℕ→ℕ→ℝ) (b:ℕ):Prop where
  first:Window 6 (oddCharge b) (A b) (Y b)
  shifted:Inputs A Y (b+1)
theorem left {A:ℕ→ℝ} {Y:ℕ→ℕ→ℕ→ℝ} {b:ℕ} (raw:Data A Y b):Inputs A Y b:=by
  intro j
  by_cases endj:j.val=6
  · simpa only [endj,Nat.sub_self,Nat.add_zero] using raw.first
  · let next:Fin 7:=⟨j.val+1,by have:=j.isLt;omega⟩
    have R:=raw.shifted next
    change Window (j.val+1) (oddCharge (b+1+(6-(j.val+1)))) (A (b+1+(6-(j.val+1)))) (Y (b+1+(6-(j.val+1)))) at R
    rw [show b+1+(6-(j.val+1))=b+(6-j.val) by have:=j.isLt;omega] at R
    intro q l d;exact R q l (by omega)
theorem costs: (∑q∈range 7,7-q)+(∑j∈range 7,∑q∈range (j+1),(j-q+1))=112:=by decide +kernel
theorem pair (earlier:Earlier) (A:ℕ→ℝ) (Y:ℕ→ℕ→ℕ→ℝ) (b:ℕ)
    (regular:∀i:Fin 8,A (b+i.val)≠0) (raw:Data A Y b):
    observed A Y b=probe b ∧ observed A Y (b+1)=probe (b+1):=by
  have small:Nonzero A b:=fun j=>regular ⟨6-j.val,by omega⟩
  have next:Nonzero A (b+1):=by
    intro j;have R:=regular ⟨1+(6-j.val),by omega⟩
    simpa only [Nat.add_assoc] using R
  exact ⟨(MellinOddKKSixthPhysicalWindows.calibrated _ _ _ small (left raw)).trans
    (congrArg (fun x:ℚ=>(x:ℝ)) (binwise earlier b)),
    (MellinOddKKSixthPhysicalWindows.calibrated _ _ _ next raw.shifted).trans
    (congrArg (fun x:ℚ=>(x:ℝ)) (binwise earlier (b+1)))⟩
theorem bracket (earlier:Earlier) (A:ℕ→ℝ) (Y:ℕ→ℕ→ℕ→ℝ) (b:ℕ)
    (regular:∀i:Fin 8,A (b+i.val)≠0) (raw:Data A Y b):
    ((b:ℝ)+7)*observed A Y (b+1)-((b:ℝ)+6)*observed A Y b<125520/1001 ∧
    125520/1001<observed A Y b-2171280/(1001*((b:ℝ)+6)) ∧
    observed A Y (b+1)<observed A Y b:=by
  obtain ⟨lo,hi⟩:=pair earlier A Y b regular raw
  rw [lo,hi];have R:=MellinOddKKSixthFiniteBrackets.bracketing b
  exact ⟨R.1,R.2.1,R.2.2.2⟩
#print axioms bracket
end
end AdS4CFT3.MellinOddKKSixthTwoWindowReadout
