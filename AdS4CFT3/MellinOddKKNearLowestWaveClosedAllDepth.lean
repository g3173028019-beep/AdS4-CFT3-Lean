import AdS4CFT3.MellinOddKKNearLowestShellWeight
import AdS4CFT3.MellinOddKKLowestWaveShellBalance
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Fully closed non-clipped near-lowest physical descendant at all depths

In the original radial sum one shell does not contribute to
the target two units above the lowest spin. Every retained
shell is its true analytically solved lowest factor times the
solved near-lowest shell ratio. The remaining weighted sum is
exactly the proved contiguous terminating beta contraction.
The final expression contains only finite rising products,
factorials and rational factors, with no angular or radial
summation or numerical interpolation.
-/
namespace AdS4CFT3.MellinOddKKNearLowestWaveClosedAllDepth
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKPrunedShellNormalizedReadout (readout)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

def wave (A:ℚ) (J e:ℕ):ℚ:=
  MellinOddKKLowestWaveShellBalance.common A J (e+1)*
    MellinOddKKNearLowestShellWeight.common A J (e+1)*
    MellinOddKKNearLowestWeightedRadialSum.closed A J e

theorem normalized {A:ℚ} (hA:1/2<A) (j e:ℕ) (H:e+1≤j):
    direct A (2*j) (e+1) (2*(j-e))=wave A (2*j) e:=by
  let J:=2*j;let d:=e+1;let L:=2*(j-e)
  have JD:2*d≤J:=by unfold J d;omega
  change direct A J d L=wave A J e
  unfold direct
  rw [show (J-L)/2=e by unfold J L;omega,min_eq_right (by unfold d;omega),mul_sum]
  have E:(∑r∈range (e+1),clipped A J d*
      (radialFactor A J d r*scaleFactor A J r*readout (A+r) (J-2*r) (d-r) L))=
    (MellinOddKKLowestWaveShellBalance.common A J d*MellinOddKKNearLowestShellWeight.common A J d)*
      ∑r∈range (e+1),MellinOddKKLowestWaveBalancedRadialSum.term A J d r*
        MellinOddKKNearLowestWeightedRadialSum.weight A J d r:=by
    rw [mul_sum]
    apply sum_congr rfl;intro r hr
    have R:r<d:=by have:=mem_range.mp hr;unfold d;omega
    have Z:1/2<A+r:=by linarith [Nat.cast_nonneg (α:=ℚ) r]
    have F:=MellinOddKKNearLowestShellRatioClosed.exact Z (j-r) (d-r) (by omega) (by omega)
    rw [show 2*(j-r)=J-2*r by unfold J;omega,show J-2*r-2*(d-r)+2=L by unfold J d L;omega] at F
    rw [F]
    calc
      _=(clipped A J d*radialFactor A J d r*scaleFactor A J r*
          MellinOddKKLowestWaveShellClosed.closed (A+r) (J-2*r) (d-r))*
          MellinOddKKNearLowestShellRatioClosed.ratio (A+r) (↑(J-2*r)) (↑(d-r)):=by ring
      _=_:=by
        rw [MellinOddKKLowestWaveShellBalance.exact hA J d r JD (by omega),
          MellinOddKKNearLowestShellWeight.exact hA J d r JD R]
        ring
  rw [E]
  change _=wave A J e
  rw [MellinOddKKNearLowestWeightedRadialSum.exact hA J e JD]
  rfl

theorem actual (p i j e:ℕ) (hp:1<(p:ℚ)) (H:e+1≤j):
    transfer p i (2*j) (e+1) (2*(j-e))=head₀ p i (2*j)*wave (a₀ p+i) (2*j) e:=by
  rw [MellinOddKKPrunedShellPhysicalTransfer.actual_in_band p i j (e+1) _ hp (by omega),
    normalized (by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]) j e H]

#print axioms actual
end
end AdS4CFT3.MellinOddKKNearLowestWaveClosedAllDepth
