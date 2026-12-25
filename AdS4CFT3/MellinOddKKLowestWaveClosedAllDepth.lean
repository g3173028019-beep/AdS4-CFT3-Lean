import AdS4CFT3.MellinOddKKLowestWaveShellBalance
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Exact all-depth lowest physical collinear transfer in the non-clipped band

All radial shells of the original Mack/Barnes descendant contribute
at L=J−2d. Their exact top-column markers and centered beta
difference moments produce the terminating balanced radial sum.
Its charge-dependent factors cancel the physical Ward envelope
exactly, leaving only the spin falling factorial and one radial
rising product. The Ward head is restored at the actual endpoint.
This is derived for every even J≥2d, not a continuation into the
distinct clipped spin regime J<2d.
-/
namespace AdS4CFT3.MellinOddKKLowestWaveClosedAllDepth
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKPrunedShellNormalizedReadout (readout)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKLowestWaveShellBalance (common)
open MellinOddKKLowestWaveBalancedRadialSum (term)
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

def lowest (J d:ℕ):ℚ:=
  (-1:ℚ)^d*(J.descFactorial (2*d):ℚ)/
    ((d.factorial:ℚ)*poch (J+1/2-d) d)

theorem normalized {A:ℚ} (hA:1/2<A) (j d:ℕ) (h:d≤j):
    direct A (2*j) d (2*(j-d))=lowest (2*j) d:=by
  let J:=2*j;let L:=2*(j-d)
  have H:2*d≤J:=by unfold J;omega
  have E:J-L=2*d:=by unfold J L;omega
  have J0:(2:ℚ)*d≤J:=by exact_mod_cast H
  have A0:0<A:=by linarith
  have a0:0<A+J-d:=by linarith [Nat.cast_nonneg (α:=ℚ) d]
  change direct A J d L=lowest J d
  unfold direct
  rw [E,show 2*d/2=d by omega,min_self,mul_sum]
  have T:(∑r∈range (d+1),clipped A J d*
      (radialFactor A J d r*scaleFactor A J r*readout (A+r) (J-2*r) (d-r) L))=
      common A J d*∑r∈range (d+1),term A J d r:=by
    rw [mul_sum]
    apply sum_congr rfl;intro r hr
    have R:r≤d:=by have:=mem_range.mp hr;omega
    have RJ:r≤j:=R.trans h
    have HA:1/2<A+r:=by linarith [Nat.cast_nonneg (α:=ℚ) r]
    have F:=MellinOddKKLowestWaveShellClosed.actual HA (j-r) (d-r) (by omega)
    rw [show 2*(j-r)=J-2*r by unfold J;omega,
      show J-2*r-2*(d-r)=L by unfold J L;omega] at F
    rw [F]
    calc
      _=clipped A J d*radialFactor A J d r*scaleFactor A J r*
          MellinOddKKLowestWaveShellClosed.closed (A+r) (J-2*r) (d-r):=by ring
      _=_:=MellinOddKKLowestWaveShellBalance.exact hA J d r H R
  rw [T,MellinOddKKLowestWaveBalancedRadialSum.exact hA J d H]
  unfold common lowest
  have Pa:poch A d≠0:=(positive A0 _).ne'
  have Pb:poch (A+J-d) d≠0:=(positive a0 _).ne'
  field_simp [Pa,Pb] <;> ring

theorem actual (p i j d:ℕ) (hp:1<(p:ℚ)) (h:d≤j):
    transfer p i (2*j) d (2*(j-d))=head₀ p i (2*j)*lowest (2*j) d:=by
  rw [MellinOddKKPrunedShellPhysicalTransfer.actual_in_band p i j d _ hp (by omega),
    normalized (by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]) j d h]

#print axioms actual
end
end AdS4CFT3.MellinOddKKLowestWaveClosedAllDepth
