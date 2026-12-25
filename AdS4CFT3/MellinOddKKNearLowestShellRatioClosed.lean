import AdS4CFT3.MellinOddKKNearLowestObservationSecond
import AdS4CFT3.MellinOddKKLowestWaveShellClosed
/-!
# Exact single-product ratio of the two lowest original shell waves

The near-lowest inverse uses the three actual observations
with weights 2a, −2(2a+1), 2a+2. The first two observations
are identical, so only their common factor and the third
rational coefficient remain. The resulting ratio is an exact
rational function of the actual original spin, charge and
radial depth, valid throughout M≥2D>0.
-/
namespace AdS4CFT3.MellinOddKKNearLowestShellRatioClosed
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
open MellinOddKKFiniteEnvelopeInverse (inverse)
open MellinOddKKClosedCollinearInverse (scalar)
open MellinOddKKNearLowestObservationCommon (base)
open MellinOddKKNearLowestObservationSecond (physicalFactor)
open MellinOddKKLowestWaveShellClosed (closed)
noncomputable section

def ratio (z M D:ℚ):ℚ:=
  -D*(M+z)*(M+2*z)*(M+z-D)*(D+z-1)*(M+2*z-1)*(M+z-D+1)/
    ((2*D-1)*(M-2*D+2)*(M-2*D+1)*(2*M+2*z+1)*(2*M+4*z-1)*(2*M+2*z-2*D+1))

theorem scalar_product {z:ℚ} (hz:1/2<z) (M D:ℕ) (H:2*D≤M):
    let s:=M-2*D;let a:=z+M-D
    scalar (z+D) s 2*(2*a+2)=a*(a+1)^2/(4*(2*a+1)):=by
  dsimp only
  unfold scalar
  rw [Nat.cast_sub H]
  push_cast
  have Z:0<z+(M:ℚ)-D:=by
    have T:(2:ℚ)*D≤M:=by exact_mod_cast H
    linarith [Nat.cast_nonneg (α:=ℚ) D]
  rw [show (z+D+((M:ℚ)-2*D))=z+M-D by ring]
  norm_num [poch]
  field_simp (disch:=positivity) <;> ring

theorem factor_exact {z:ℚ} (hz:1/2<z) (M D:ℕ) (H:2*D≤M) (D0:0<D):
    let a:=z+M-D
    a*(a+1)^2/(4*(2*a+1))*(physicalFactor z M D-1)=ratio z M D:=by
  dsimp only
  unfold physicalFactor ratio MellinOddKKNearLowestBetaRatios.two_factor
    MellinOddKKNearLowestBetaRatios.odd_factor MellinOddKKNearLowestBetaRatios.lower_factor
    MellinOddKKNewtonTopThreeRatios.numerator
  dsimp only
  have M0:2*(D:ℚ)≤M:=by exact_mod_cast H
  have D1:(1:ℚ)≤D:=by exact_mod_cast D0
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem exact {z:ℚ} (hz:1/2<z) (m D:ℕ) (H:D≤m) (D0:0<D):
    readout z (2*m) D ((2*m-2*D)+2)=closed z (2*m) D*ratio z (2*m:ℕ) D:=by
  let M:=2*m;let s:=M-2*D;let a:=z+M-D
  have MD:2*D≤M:=by unfold M;omega
  have E:z+(D:ℚ)+(s:ℚ)=a:=by unfold a s;rw [Nat.cast_sub MD];push_cast;ring
  have B:base z M D=closed z M D:=by
    have L:=MellinOddKKLowestWaveShellClosed.actual hz m D H
    rw [MellinOddKKLowestWaveShellClosed.lowest_inverse,
      MellinOddKKNearLowestObservationCommon.zero hz m D H] at L
    exact L
  unfold readout inverse
  dsimp only
  rw [ite_eq_right (by omega),show 2*m-2*D+2-(2*m-2*D)=2 by omega,ite_eq_right (by decide)]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,show (2:ℕ).choose 0=1 by decide,
    show (2:ℕ).choose 1=2 by decide,show (2:ℕ).choose 2=1 by decide,Nat.cast_zero,
    Nat.cast_one,Nat.cast_ofNat,show (2:ℕ)-0=2 by decide,show (2:ℕ)-1=1 by decide,
    Nat.sub_self,pow_zero,pow_one,neg_sq,one_mul,mul_one,add_zero,poch]
  rw [MellinOddKKNearLowestObservationCommon.zero hz m D H,
    MellinOddKKNearLowestObservationCommon.first hz m D H D0,
    MellinOddKKNearLowestObservationSecond.exact hz m D H D0]
  change scalar (z+D) s 2*(2*(z+D+s)*base z M D+
    (-2:ℚ)*(2*(z+D+s)+1)*base z M D+(2*(z+D+s)+2)*(base z M D*physicalFactor z M D))=_
  rw [E,B]
  calc
    _=closed z M D*(scalar (z+D) s 2*(2*a+2)*(physicalFactor z M D-1)):=by ring
    _=_:=by rw [scalar_product hz M D MD,factor_exact hz M D MD D0]

#print axioms exact
end
end AdS4CFT3.MellinOddKKNearLowestShellRatioClosed
