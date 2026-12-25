import AdS4CFT3.MellinOddKKThirdLowShellFactor
import AdS4CFT3.MellinOddKKThirdLowRadialClosed
import AdS4CFT3.MellinOddKKLowestWaveShellBalance
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Fully closed non-clipped third-lowest physical descendant at all depths

The radial support is decreased by two, and the exact physical
third-lowest shell factor multiplies the independently solved lowest
shell. Its only live radial dependence is the previously proved
twice-lowered companion sum. This connects the original absolute
Ward transfer to products and at most three contiguous closed terms
for every regular even external spin and depth, without scalar
or finite-spin fitting.
-/
namespace AdS4CFT3.MellinOddKKThirdLowWaveClosedAllDepth
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKPrunedShellNormalizedReadout (readout)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKThirdLowShellFactor (constant radial)
open MellinOddKKThirdLowRadialWeight (weight)
noncomputable section

def wave (A:ℚ) (J e:ℕ):ℚ:=
    MellinOddKKLowestWaveShellBalance.common A J (e+2)*
      constant (A+e+2) ((J-2*(e+2):ℕ):ℚ)*
      MellinOddKKThirdLowRadialClosed.closed A J e

theorem radial_exact {A:ℚ} (hA:1/2<A) (J d r:ℕ) (H:2*d≤J) (R:r+2≤d):
    radial (A+r+((d-r:ℕ):ℚ)) ((J-2*r-2*(d-r):ℕ):ℚ) ((d-r:ℕ):ℚ)=weight A J d r:=by
  have RR:r≤d:=by omega
  have RJ:2*r≤J:=by omega
  rw [show J-2*r-2*(d-r)=J-2*d by omega,Nat.cast_sub RR,Nat.cast_sub H]
  push_cast
  unfold radial weight MellinOddKKThirdLowShellPolynomial.depDen
  dsimp only
  rw [Nat.cast_sub RR]
  rw [show A+(r:ℚ)+(d-r)+(J-2*d)+(d-r)=A+J-r by ring,
    show 2*(A+(r:ℚ)+(d-r)+(J-2*d))+2*(d-r)+1=2*(A+J+1/2-r) by ring,
    show 2*(A+(r:ℚ)+(d-r)+(J-2*d))+2*(d-r)+3=2*(A+J+1/2-r+1) by ring]
  have J0:(2:ℚ)*d≤J:=by exact_mod_cast H
  have D0:(r:ℚ)+2≤d:=by exact_mod_cast R
  have W:0<A+J+1/2-r:=by linarith [Nat.cast_nonneg (α:=ℚ) d]
  field_simp (disch:=first|positivity|linarith) <;> ring

theorem normalized {A:ℚ} (hA:1/2<A) (j e:ℕ) (H:e+2≤j):
    direct A (2*j) (e+2) (2*(j-e))=wave A (2*j) e:=by
  let J:=2*j;let d:=e+2;let L:=2*(j-e)
  have JD:2*d≤J:=by unfold J d;omega
  change direct A J d L=wave A J e
  unfold direct
  rw [show (J-L)/2=e by unfold J L;omega,min_eq_right (by unfold d;omega),mul_sum]
  have E:(∑r∈range (e+1),clipped A J d*
      (radialFactor A J d r*scaleFactor A J r*readout (A+r) (J-2*r) (d-r) L))=
    (MellinOddKKLowestWaveShellBalance.common A J d*constant (A+d) ((J-2*d:ℕ):ℚ))*
      ∑r∈range (e+1),MellinOddKKLowestWaveBalancedRadialSum.term A J d r*weight A J d r:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro r hr
    have R:r+2≤d:=by have:=mem_range.mp hr;unfold d;omega
    have Z:1/2<A+r:=by linarith [Nat.cast_nonneg (α:=ℚ) r]
    have F:=MellinOddKKLowestPlusFourRelativeShell.exact Z (j-r) (d-r) (by omega) (by omega)
    rw [show 2*(j-r)=J-2*r by unfold J;omega,show J-2*r-2*(d-r)+4=L by unfold J d L;omega] at F
    rw [F,MellinOddKKThirdLowShellFactor.exact Z _ _ (by omega) (by omega)]
    calc
      _=(clipped A J d*radialFactor A J d r*scaleFactor A J r*
          MellinOddKKLowestWaveShellClosed.closed (A+r) (J-2*r) (d-r))*
          (constant (A+r+((d-r:ℕ):ℚ)) ((J-2*r-2*(d-r):ℕ):ℚ)*
            radial (A+r+((d-r:ℕ):ℚ)) ((J-2*r-2*(d-r):ℕ):ℚ) ((d-r:ℕ):ℚ)):=by ring
      _=_:=by
        rw [MellinOddKKLowestWaveShellBalance.exact hA J d r JD (by omega),
          radial_exact hA J d r JD R,Nat.cast_sub (by omega:r≤d),
          show A+(r:ℚ)+(d-r)=A+d by ring,show J-2*r-2*(d-r)=J-2*d by omega]
        ring
  rw [E]
  change _=wave A J e
  rw [MellinOddKKThirdLowRadialClosed.exact hA J e JD]
  unfold wave d
  push_cast
  ring

theorem actual (p i j e:ℕ) (hp:1<(p:ℚ)) (H:e+2≤j):
    transfer p i (2*j) (e+2) (2*(j-e))=head₀ p i (2*j)*wave (a₀ p+i) (2*j) e:=by
  rw [MellinOddKKPrunedShellPhysicalTransfer.actual_in_band p i j (e+2) _ hp (by omega),
    normalized (by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]) j e H]

#print axioms actual
end
end AdS4CFT3.MellinOddKKThirdLowWaveClosedAllDepth
