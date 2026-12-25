import AdS4CFT3.MellinOddKKRelativeSpinSource
/-!
# All-depth product factors from the genuine collinear weight shifts

The original weight has an exact one-step radial ratio and a
two-spin ratio. Iterating them gives products of short affine
factors at arbitrary depth, without evaluating the large-spin
Pochhammer ladders or introducing a fitted coefficient.
This factorization is useful for the physical higher-shell
rational balance.
-/
namespace AdS4CFT3.MellinOddKKRelativeWeightShiftProducts
open Finset
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ)
open MellinOddKKFirstRadialWeightShifts (radial_weight spin_weight)
noncomputable section

def radialProduct (A J:ℚ) (d:ℕ):ℚ:=∏i∈range d,shiftA (A+i) J
def spinProduct (A J:ℚ) (k:ℕ):ℚ:=∏i∈range k,shiftJ A (J+2*i)

theorem radial {A:ℚ} (H:0<A) (J d:ℕ):
    weight (A+d) J=weight A J*radialProduct A J d:=by
  induction d with
  | zero=>simp [radialProduct]
  | succ d IH=>
    rw [show A+((d+1:ℕ):ℚ)=(A+d)+1 by push_cast;ring,
      radial_weight (by positivity:0<A+d),IH]
    unfold radialProduct
    rw [prod_range_succ]
    ring

theorem spin {A:ℚ} (H:0<A) (J k:ℕ):
    weight A (J+2*k)=weight A J*spinProduct A J k:=by
  induction k with
  | zero=>simp [spinProduct]
  | succ k IH=>
    rw [show J+2*(k+1)=J+2*k+2 by omega,spin_weight H,IH]
    unfold spinProduct
    rw [prod_range_succ]
    push_cast
    ring

#print axioms radial
#print axioms spin
end
end AdS4CFT3.MellinOddKKRelativeWeightShiftProducts
