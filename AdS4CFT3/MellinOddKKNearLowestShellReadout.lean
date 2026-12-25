import AdS4CFT3.MellinOddKKLowTiltPhysicalMark
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Actual next-to-lowest physical even descendant at arbitrary depth

For the non-clipped shell M≥2D with D≥1 the spin s+2 is
two units above the lowest original collinear spin s=M−2D.
The exact inverse uses only three Taylor displacements.
Each is an all-depth closed beta expression with at most
three live marks. The resulting original radial sum has
exactly d retained shells. No angular node or spin fit.
-/
namespace AdS4CFT3.MellinOddKKNearLowestShellReadout
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
open MellinOddKKFiniteEnvelopeInverse (inverse)
open MellinOddKKClosedCollinearInverse (scalar)
open MellinOddKKLowTiltPhysicalMark (observation)
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

def shell (z:ℚ) (M D:ℕ):ℚ:=
  let s:=M-2*D;let a:=z+D+s
  scalar (z+D) s 2*
    (2*a*observation z M D 0-2*(2*a+1)*observation z M D 1+
      (2*a+2)*observation z M D 2)

theorem shell_exact {z:ℚ} (hz:1/2<z) (m D:ℕ) (H:D≤m):
    readout z (2*m) D ((2*m-2*D)+2)=shell z (2*m) D:=by
  let M:=2*m;let s:=M-2*D;let a:=z+D+s
  unfold readout inverse shell
  dsimp only
  rw [ite_eq_right (by omega),show 2*m-2*D+2-(2*m-2*D)=2 by omega,
    ite_eq_right (by decide)]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,show (2:ℕ).choose 0=1 by decide,
    show (2:ℕ).choose 1=2 by decide,show (2:ℕ).choose 2=1 by decide,Nat.cast_zero,
    Nat.cast_one,Nat.cast_ofNat,show (2:ℕ)-0=2 by decide,show (2:ℕ)-1=1 by decide,
    Nat.sub_self,pow_zero,pow_one,neg_sq,one_mul,mul_one,add_zero,poch]
  rw [MellinOddKKLowTiltPhysicalMark.observed_exact hz m D 0 H (by decide),
    MellinOddKKLowTiltPhysicalMark.observed_exact hz m D 1 H (by decide),
    MellinOddKKLowTiltPhysicalMark.observed_exact hz m D 2 H (by decide)]
  ring

def wave (A:ℚ) (J d:ℕ):ℚ:=
  clipped A J d*∑r∈range d,radialFactor A J d r*scaleFactor A J r*
    shell (A+r) (J-2*r) (d-r)

theorem normalized {A:ℚ} (hA:1/2<A) (j d:ℕ) (H:d≤j) (D:0<d):
    direct A (2*j) d (2*(j-d+1))=wave A (2*j) d:=by
  unfold direct wave
  rw [show (2*j-2*(j-d+1))/2=d-1 by omega,min_eq_right (by omega),show d-1+1=d by omega]
  congr 1
  apply sum_congr rfl;intro r hr
  have R:r<d:=mem_range.mp hr
  have F:=shell_exact (by linarith [Nat.cast_nonneg (α:=ℚ) r]:1/2<A+r) (j-r) (d-r) (by omega)
  rw [show 2*(j-r)=2*j-2*r by omega,
    show 2*j-2*r-2*(d-r)+2=2*(j-d+1) by omega] at F
  rw [F]

theorem actual (p i j d:ℕ) (hp:1<(p:ℚ)) (H:d≤j) (D:0<d):
    transfer p i (2*j) d (2*(j-d+1))=head₀ p i (2*j)*wave (a₀ p+i) (2*j) d:=by
  rw [MellinOddKKPrunedShellPhysicalTransfer.actual_in_band p i j d _ hp (by omega),
    normalized (by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]) j d H D]

#print axioms actual
end
end AdS4CFT3.MellinOddKKNearLowestShellReadout
