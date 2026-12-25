import AdS4CFT3.MellinOddKKNestedWardReadouts
import AdS4CFT3.MellinOddKKSixthFreshRawMatch
import AdS4CFT3.MellinOddKKSixthFiniteBrackets
/-!
# Attach the exact 112-equation union to the archived sixth optical cut

The archive contains the compiled signed six-diagonal input and the
independent physical shrinking-bin theorem. This adapter names those
exports. The new nested-window construction has its own kernel receipt
and does not re-run the 44 scalar interpolation nodes.
-/
namespace AdS4CFT3.MellinOddKKSixthAdjacentPhysical
open Finset
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeReadout (source₀ block₀ head₀)
open MellinOddKKSixthPhysicalWindows (Inputs Nonzero Window)
open MellinOddKKSixthChargeUnits (observed)
open MellinOddKKSixthFreshRawMatch (Earlier binwise)
open MellinOddKKSixthFiniteBrackets (probe)
open MellinOddKKNestedWardReadouts (Triangle Sweep)
noncomputable section

def ward (A:ℕ→ℝ) (Y:ℕ→ℕ→ℕ→ℝ) (k q l:ℕ):Prop :=
  A k*(source₀ (oddCharge k) q (2*l):ℝ)=
    (∑i:Fin q,∑j:Fin (l+(q-i.val)+1),Y k i j*(block₀ (oddCharge k) i (2*j) (q-i) (2*l):ℝ))+
    (∑j:Fin l,Y k q j*(block₀ (oddCharge k) q (2*j) 0 (2*l):ℝ))+
    Y k q l*(head₀ (oddCharge k) q (2*l):ℝ)

theorem recover_left {A:ℕ→ℝ} {Y:ℕ→ℕ→ℕ→ℝ} {b:ℕ}
    (edge:Window 6 (oddCharge b) (A b) (Y b))
    (next:Inputs A Y (b+1)):Inputs A Y b :=
  MellinOddKKNestedWardReadouts.previous (E:=ward A Y) (d:=6) (b:=b) edge next

theorem consecutive (A:ℕ→ℝ) (Y:ℕ→ℕ→ℕ→ℝ) (b s:ℕ) :
    (∀t,t≤s → Inputs A Y (b+t)) ↔
    (∀t,t<s → Window 6 (oddCharge (b+t)) (A (b+t)) (Y (b+t))) ∧ Inputs A Y (b+s) :=
  MellinOddKKNestedWardReadouts.consecutive (ward A Y) 6 b s

theorem pair {A:ℕ→ℝ} {Y:ℕ→ℕ→ℕ→ℝ} {b:ℕ} (history:Earlier)
    (nz:∀i:Fin 8,A (b+i.val)≠0)
    (edge:Window 6 (oddCharge b) (A b) (Y b))
    (next:Inputs A Y (b+1)):
    observed A Y b=probe b ∧ observed A Y (b+1)=probe (b+1):=by
  have leftNZ:Nonzero A b:=fun j=>nz ⟨6-j.val,by omega⟩
  have rightNZ:Nonzero A (b+1):=by
    intro j
    have R:=nz ⟨1+(6-j.val),by omega⟩
    simpa only [Nat.add_assoc] using R
  have attach (k:ℕ) (ok:Nonzero A k) (raw:Inputs A Y k):observed A Y k=probe k:=
    (MellinOddKKSixthPhysicalWindows.calibrated A Y k ok raw).trans
      (congrArg (fun v:ℚ=>(v:ℝ)) (binwise history k))
  exact ⟨attach b leftNZ (recover_left edge next),attach (b+1) rightNZ next⟩

theorem two_sided {A:ℕ→ℝ} {Y:ℕ→ℕ→ℕ→ℝ} {b:ℕ} (history:Earlier)
    (nz:∀i:Fin 8,A (b+i.val)≠0)
    (edge:Window 6 (oddCharge b) (A b) (Y b)) (next:Inputs A Y (b+1)):
    ((b:ℝ)+7)*observed A Y (b+1)-((b:ℝ)+6)*observed A Y b<125520/1001 ∧
    125520/1001<observed A Y b-2171280/(1001*((b:ℝ)+6)) ∧
    observed A Y (b+1)<observed A Y b:=by
  obtain ⟨first,second⟩:=pair history nz edge next
  rw [first,second]
  have R:=MellinOddKKSixthFiniteBrackets.bracketing b
  exact ⟨R.1,R.2.1,R.2.2.2⟩
end
end AdS4CFT3.MellinOddKKSixthAdjacentPhysical
