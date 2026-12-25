import AdS4CFT3.MellinOddKKGroupedMarkedObservation
/-!
# Exact finite support of the original grouped angular inner moment

A grouped physical mark contributes only if its actual Newton
falling-factorial order does not exceed the observation's
Taylor displacement. Below that support the entire original
beta polynomial is identically zero, for arbitrary rational
charge and spin and every radial depth. This permits removing
dead marks before any finite polynomial expansion.
-/
namespace AdS4CFT3.MellinOddKKGroupedMarkedObservation
open Finset
noncomputable section

theorem inner_zero (A J:ℚ) (d r x j:ℕ) (H:x<2*d-2*r-j):
    inner A J d r x j=0:=by
  unfold inner
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr H]
  simp

#print axioms inner_zero
end
end AdS4CFT3.MellinOddKKGroupedMarkedObservation
