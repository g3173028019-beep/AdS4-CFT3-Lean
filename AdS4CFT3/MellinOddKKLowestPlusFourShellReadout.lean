import AdS4CFT3.MellinOddKKLowTiltFivePhysicalMark
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Actual lowest-plus-four physical even descendant at arbitrary depth

The shell inverse at s+4 uses exactly five original
observations. Each is the same highest physical marker times
at most five closed beta-product terms. Thus every nonclipped
shell has a genuinely bounded angular computation, independent
of spin and radial depth. The absolute radial sum uses only
d−1 retained shells; its further analytic collapse is separate.
-/
namespace AdS4CFT3.MellinOddKKLowestPlusFourShellReadout
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKLowTiltFivePhysicalMark (observationFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
open MellinOddKKFiniteEnvelopeInverse (inverse)
open MellinOddKKClosedCollinearInverse (scalar)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

def shell (z:ℚ) (M D:ℕ):ℚ:=
    let s:=M-2*D;let a:=z+D+s
    scalar (z+D) s 4*coeff M D (2*D) z*
      ∑x∈range 5,(-1:ℚ)^(4-x)*((4:ℕ).choose x:ℚ)*poch (2*a+x) 3*
        observationFactor z M D x

theorem shell_exact {z:ℚ} (hz:1/2<z) (m D:ℕ) (H:D≤m) (D2:2≤D):
    readout z (2*m) D ((2*m-2*D)+4)=shell z (2*m) D:=by
  let M:=2*m;let s:=M-2*D;let a:=z+D+s
  unfold readout inverse shell
  dsimp only
  rw [ite_eq_right (by omega),show 2*m-2*D+4-(2*m-2*D)=4 by omega,ite_eq_right (by decide)]
  have E:(∑x∈range 5,(-1:ℚ)^(4-x)*((4:ℕ).choose x:ℚ)*poch (2*a+x) 3*
      observed z M D x)=coeff M D (2*D) z*
      ∑x∈range 5,(-1:ℚ)^(4-x)*((4:ℕ).choose x:ℚ)*poch (2*a+x) 3*
        observationFactor z M D x:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    have X:x≤4:=by have:=mem_range.mp hx;omega
    rw [MellinOddKKLowTiltFivePhysicalMark.observed_exact hz m D x H D2 X]
    ring
  change scalar (z+D) s 4*(∑x∈range 5,(-1:ℚ)^(4-x)*((4:ℕ).choose x:ℚ)*
    poch (2*a+x) 3*observed z M D x)=_
  rw [E]
  ring

def wave (A:ℚ) (J d:ℕ):ℚ:=
    clipped A J d*∑r∈range (d-1),radialFactor A J d r*scaleFactor A J r*
      shell (A+r) (J-2*r) (d-r)

theorem normalized {A:ℚ} (hA:1/2<A) (j d:ℕ) (H:d≤j) (D:2≤d):
    direct A (2*j) d (2*(j-d+2))=wave A (2*j) d:=by
  unfold direct wave
  rw [show (2*j-2*(j-d+2))/2=d-2 by omega,min_eq_right (by omega),show d-2+1=d-1 by omega]
  congr 1
  apply sum_congr rfl
  intro r hr
  have R:r+2≤d:=by have:=mem_range.mp hr;omega
  have F:=shell_exact (by linarith [Nat.cast_nonneg (α:=ℚ) r]:1/2<A+r) (j-r) (d-r) (by omega) (by omega)
  rw [show 2*(j-r)=2*j-2*r by omega,
    show 2*j-2*r-2*(d-r)+4=2*(j-d+2) by omega] at F
  rw [F]

theorem actual (p i j d:ℕ) (hp:1<(p:ℚ)) (H:d≤j) (D:2≤d):
    transfer p i (2*j) d (2*(j-d+2))=head₀ p i (2*j)*wave (a₀ p+i) (2*j) d:=by
  rw [MellinOddKKPrunedShellPhysicalTransfer.actual_in_band p i j d _ hp (by omega),
    normalized (by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]) j d H D]

#print axioms actual
end
end AdS4CFT3.MellinOddKKLowestPlusFourShellReadout
