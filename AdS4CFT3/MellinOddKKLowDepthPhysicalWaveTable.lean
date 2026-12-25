import AdS4CFT3.MellinOddKKThirdRadialRelativeClosed
/-!
# Uniform original true low-depth Ward wave table at all physical charges

The already established original relative transfer theorems for
depths one, two and three are organized into a single function.
Every physically supported displacement (including the actual
clipped cases) is attached to its original absolute Ward head.
This generic finite-support table avoids redoing the same nine
physical transport cases for each higher charge.
-/
namespace AdS4CFT3.MellinOddKKLowDepthPhysicalWaveTable
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKRelativePhysicalTransfer (relative factored)
open MellinOddKKThirdRadialRelativeClosed
open MellinOddKKFirstRadialPublishedFactor (X Y)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKThirdRadialPrimaryFactor (X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
noncomputable section

def W (A J:ℚ):ℕ→ℕ→ℚ
  | 1,0=>X A J
  | 1,1=>Y J
  | 2,0=>highest A J
  | 2,1=>middle A J
  | 2,2=>lowest J
  | 3,0=>X3 A J
  | 3,1=>wave1 A J
  | 3,2=>wave2 A J
  | 3,3=>W3 J
  | _,_=>0

theorem relative_exact (p i d k l:ℕ) (hp:1<(p:ℚ)) (D:1≤d∧d≤3) (K:k≤d):
    relative p i (l+k) d l=W (a₀ p+i) (2*(l+k):ℕ) d k:=by
  obtain ⟨D0,D1⟩:=D
  interval_cases d
  · interval_cases k
    · simpa only [W,Nat.add_zero] using same1 p i l hp
    · exact next1 p i l
  · interval_cases k
    · simpa only [W,Nat.add_zero] using same2 p i l hp
    · exact next2 p i l
    · exact third2 p i l
  · interval_cases k
    · simpa only [W,Nat.add_zero] using same3 p i l hp
    · exact next3 p i l hp
    · exact third3 p i l hp
    · exact fourth3 p i l hp

theorem actual (p i d k l:ℕ) (hp:1<(p:ℚ)) (D:1≤d∧d≤3) (K:k≤d):
    transfer p i (2*(l+k)) d (2*l)=head₀ p i (2*(l+k))*W (a₀ p+i) (2*(l+k):ℕ) d k:=by
  rw [←factored p i (l+k) d l hp,relative_exact p i d k l hp D K]

#print axioms actual
end
end AdS4CFT3.MellinOddKKLowDepthPhysicalWaveTable
