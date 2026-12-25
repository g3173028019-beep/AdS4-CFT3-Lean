import AdS4CFT3.MellinOddKKRadialSuccessorWeightRatioRegularOuter
/-!
# Original physical Ward transfer from the exact regular outer recursion

The new finite radial-moment recursion is attached to the original
actual even-spin physical transfer and its original absolute Ward
head. This uses the existing independently proved in-band transfer;
no gain or optical equality is assumed. The stated regular incoming
spin/depth and allowed outgoing band are essential.
-/
namespace AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKPrunedShellPhysicalTransfer (direct)
noncomputable section

theorem regular_physical_shift (p i j d k:ℕ) (hp:1<(p:ℚ))
    (Hreg:d+1≤j) (Hband:k+1≤j):
    let A:=a₀ p+i
    let L:=2*(j-(k+1))
    transfer p i (2*j) (d+1) L=
      head₀ p i (2*j)*
        (weighted A (2*j) (d+1) 0 L+
          successorK A (2*j)*direct (A+1) (2*j-2) d L-
          successorK A (2*j)*((2*j:ℕ)-1/2)*radialMoment (A+1) (2*j-2) d L):=by
  let A:ℚ:=a₀ p+i
  let L:=2*(j-(k+1))
  have HA:1/2<A:=by
    unfold A a₀
    linarith [Nat.cast_nonneg (α:=ℚ) i]
  have T:=regular_direct_shift HA (2*j) d k (by omega) (by omega)
  dsimp only at T
  rw [show 2*j-2*(k+1)=L by unfold L;omega] at T
  change transfer p i (2*j) (d+1) L=
    head₀ p i (2*j)*
      (weighted A (2*j) (d+1) 0 L+
        successorK A (2*j)*direct (A+1) (2*j-2) d L-
        successorK A (2*j)*(((2*j:ℕ):ℚ)-1/2)*radialMoment (A+1) (2*j-2) d L)
  rw [MellinOddKKPrunedShellPhysicalTransfer.actual_in_band p i j (d+1) L hp (by unfold L;omega)]
  change head₀ p i (2*j)*direct A (2*j) (d+1) L=_
  rw [T]

-- New physical endpoint direct kernel compile; prior actual in-band
-- transfer retains its independent historical standard-axiom receipt.
end
end AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
