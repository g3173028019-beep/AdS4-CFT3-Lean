import AdS4CFT3.MellinOddKKMarkedShellSpinBand
/-!
# Exact radial shell pruning of the original physical spin transfer

At fixed physical J→L only the shells r≤min(d,(J−L)/2)
are required. Each discarded original radial shell's projector
has proven upper collinear support J−2r. The theorem keeps the
full absolute radial and four-leg coefficients for the retained
shells. In particular the same-spin transfer has only r=0, and
a J−2 transfer has at most two shells at any radial depth.
-/
namespace AdS4CFT3.MellinOddKKRadialShellPrunedTransfer
open Finset
open MellinOddKKCompositionQuadrature (prune)
open MellinOddKKChargeReadout (head₀ mag₀ block₀ a₀)
open MellinOddKKIntegerReplay (radial)
open MellinOddKKIntegerAngular (denom)
open MellinOddKKDescendantFourLegFactor (scale)
open MellinOddKKPhysicalWardSpinBand (projected)
open MellinOddKKClosedCollinearProjection (project linear finite_sum)
open MellinOddKKMarkedShellSpinBand (projected_high)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKRationalDescendantCollinearExpansion (base)
noncomputable section

def angularShell (p i J d r L:ℕ):ℚ:=
  let V:ℤ:=(p:ℤ)+4+2*i
  let A:ℚ:=(V:ℚ)/2
  let u:=A-1/2
  radial V J d r/denom J r*scale u A J r*
    project (A+d) (fun n=>projected (J-2*r) (d-r) n (A+r) (u+r) (A+d)) L

theorem full (p i J d L:ℕ) (hp:1<(p:ℚ)):
    let A:=a₀ (p:ℚ)+i
    transfer p i J d L=head₀ p i J*mag₀ A J d*
      ∑r∈range (min d (J/2)+1),angularShell p i J d r L:=by
  let V:ℤ:=(p:ℤ)+4+2*i
  let A:ℚ:=(V:ℚ)/2
  let u:=A-1/2
  have E:a₀ (p:ℚ)+i=A:=by unfold a₀ A V;push_cast;ring
  have U:((V:ℚ)-1)/2=u:=by unfold u A;ring
  have B:base (p:ℚ) i d=A+d:=by unfold base;rw [←E]
  have F:block₀ (p:ℚ) i J d=fun n=>head₀ p i J*mag₀ A J d*
      ∑r∈range (min d (J/2)+1),radial V J d r/denom J r*
        (scale u A J r*projected (J-2*r) (d-r) n (A+r) (u+r) (A+d)):=by
    funext n
    rw [←MellinOddKKIntegerReplay.block_exact,MellinOddKKPhysicalWardSpinBand.evaluated]
    unfold MellinOddKKPhysicalWardSpinBand.physical
    dsimp only
    rw [U]
  rw [←MellinOddKKRationalPhysicalProjection.actual hp i J d,B,F,linear,finite_sum]
  change head₀ p i J*mag₀ A J d*_=head₀ p i J*mag₀ (a₀ p+i) J d*_
  rw [E]
  congr 1
  apply sum_congr rfl;intro r hr
  rw [linear,linear]
  unfold angularShell
  ring

theorem absent (p i J d r L:ℕ) (h:J-2*r<L):angularShell p i J d r L=0:=by
  unfold angularShell
  dsimp only
  have A0:1/2<((↑((p:ℤ)+4+2*i):ℚ)/2)+(d:ℚ):=by
    push_cast
    linarith [Nat.cast_nonneg (α:=ℚ) p,Nat.cast_nonneg (α:=ℚ) i,Nat.cast_nonneg (α:=ℚ) d]
  rw [projected_high A0 _ _ _ _ _ h,mul_zero]

theorem pruned (p i J d L:ℕ) (hp:1<(p:ℚ)) (h:L≤J):
    let A:=a₀ (p:ℚ)+i
    transfer p i J d L=head₀ p i J*mag₀ A J d*
      ∑r∈range (min d ((J-L)/2)+1),angularShell p i J d r L:=by
  rw [full p i J d L hp]
  congr 1
  apply prune
  · omega
  · intro r hr hR
    apply absent
    omega

theorem same_spin (p i J d:ℕ) (hp:1<(p:ℚ)):
    transfer p i J d J=head₀ p i J*mag₀ (a₀ p+i) J d*angularShell p i J d 0 J:=by
  rw [pruned p i J d J hp (by omega)]
  simp

#print axioms pruned
#print axioms same_spin
end
end AdS4CFT3.MellinOddKKRadialShellPrunedTransfer
