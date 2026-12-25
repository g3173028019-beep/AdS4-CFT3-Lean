import AdS4CFT3.MellinOddKKPrunedShellNormalizedReadout
import AdS4CFT3.MellinOddKKClippedRadialNormalizer
/-!
# Physical transfer with radial support pruning before one-sum projection

The r-th original radial angular shell has its own smaller
spin cap M=J−2r and depth d−r. It has the same lower endpoint
as the original full band, so its exact lowest envelope agrees.
Consequently the clipped absolute normalization factors
globally and every disallowed radial shell is eliminated
before exact numerical beta/mark evaluation.
-/
namespace AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
open Finset
open MellinOddKKChargeReadout (a₀ head₀ mag₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKPrunedShellNormalizedReadout (readout)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialEnvelopeFactor (lowest)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor physicalNorm physicalScale)
open MellinOddKKRadialShellPrunedTransfer (angularShell)
open MellinOddKKPhysicalWardSpinBand (projected)
open MellinOddKKClosedCollinearProjection (project)
noncomputable section

def direct (A:ℚ) (J d L:ℕ):ℚ:=
  clipped A J d*∑r∈range (min d ((J-L)/2)+1),
    radialFactor A J d r*scaleFactor A J r*readout (A+r) (J-2*r) (d-r) L

theorem sharedLowest (A:ℚ) (J d r:ℕ) (R:r≤d) (S:2*r≤J):
    lowest (A+r) (J-2*r) (d-r)=lowest A J d:=by
  unfold lowest
  dsimp only
  rw [Nat.cast_sub R,show J-2*r-2*(d-r)=J-2*d by omega,show A+(r:ℚ)+((d:ℚ)-r)=A+d by ring]

theorem actual_in_band (p i j d L:ℕ) (hp:1<(p:ℚ)) (h:L≤2*j):
    transfer p i (2*j) d L=head₀ p i (2*j)*direct (a₀ p+i) (2*j) d L:=by
  let V:ℤ:=(p:ℤ)+4+2*i
  let A:=a₀ (p:ℚ)+i;let J:=2*j
  have V0:1<V:=by unfold V;omega
  have A0:1/2<A:=by unfold A a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]
  have E:((V:ℚ)/2)=A:=by unfold V A a₀;push_cast;ring
  rw [MellinOddKKRadialShellPrunedTransfer.pruned p i J d L hp h]
  unfold direct
  change head₀ p i J*mag₀ A J d*∑r∈range (min d ((J-L)/2)+1),angularShell p i J d r L=
    head₀ p i J*(clipped A J d*∑r∈range (min d ((J-L)/2)+1),
      radialFactor A J d r*scaleFactor A J r*readout (A+r) (J-2*r) (d-r) L)
  rw [mul_assoc]
  congr 1
  rw [mul_sum,mul_sum]
  apply sum_congr rfl;intro r hr
  have H:=mem_range.mp hr
  have Rd:r≤d:=by omega
  have RJ:2*r≤J:=by omega
  have Rj:r≤j:=by unfold J at RJ;omega
  have Z:1/2<A+r:=by linarith [Nat.cast_nonneg (α:=ℚ) r]
  have D:A+r+((d-r:ℕ):ℚ)=A+d:=by rw [Nat.cast_sub Rd];ring
  have T:=MellinOddKKPrunedShellNormalizedReadout.projection Z (J-2*r) (d-r) L
  rw [D,show A+(r:ℚ)-1/2=A-1/2+r by ring,sharedLowest A J d r Rd RJ] at T
  unfold angularShell
  dsimp only
  change mag₀ A J d*(MellinOddKKIntegerReplay.radial V J d r/MellinOddKKIntegerAngular.denom J r*
      MellinOddKKDescendantFourLegFactor.scale (((V:ℚ)/2)-1/2) ((V:ℚ)/2) J r*
      project (((V:ℚ)/2)+d) (fun n=>projected (J-2*r) (d-r) n (((V:ℚ)/2)+r) (((V:ℚ)/2)-1/2+r) (((V:ℚ)/2)+d)) L)=_
  rw [E,T]
  calc
    _=(physicalNorm V J d r*lowest A J d)*readout (A+r) (J-2*r) (d-r) L:=by unfold physicalNorm physicalScale;rw [E];ring
    _=_:=by
      have X:=MellinOddKKClippedRadialNormalizer.every V j d r V0 Rj
      dsimp only at X
      rw [E] at X
      change physicalNorm V J d r*lowest A J d=
        clipped A J d*(radialFactor A J d r*scaleFactor A J r) at X
      rw [X];ring

def computed (p i j d l:ℕ):ℚ:=
  if j-d≤l ∧ l≤j then head₀ p i (2*j)*direct (a₀ p+i) (2*j) d (2*l) else 0

theorem exact (p i j d l:ℕ) (hp:1<(p:ℚ)):
    computed p i j d l=transfer p i (2*j) d (2*l):=by
  unfold computed
  split_ifs with H
  · exact (actual_in_band p i j d (2*l) hp (by omega)).symm
  · unfold transfer MellinOddKKCollinearBandProjection.band MellinOddKKRationalDescendantCollinearExpansion.low
    rw [ite_eq_right (by omega)]

#print axioms exact
end
end AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
