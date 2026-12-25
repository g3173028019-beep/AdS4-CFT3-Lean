import AdS4CFT3.MellinOddKKBandLimitedDescendant
import AdS4CFT3.MellinOddKKBarnesNewtonCoordinates
/-!
# Unconditional physical descendant cutoff and exact surviving values

Both Newton-coordinate identities are the original finite
difference theorems. After replacing the difference analytically,
only r,j,k remain; their triangular domain depends on the
radial level, not on the degree of the sampled Mellin polynomial.
-/
namespace AdS4CFT3.MellinOddKKPhysicalWardSpinBand
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (head₀ mag₀ block₀)
open MellinOddKKMixedLegBarnesMoment (RisingBasis)
open MellinOddKKBandLimitedDescendant (normal coeff marked)
open MellinOddKKMarkedSpinTriangle (outer projection)
open MellinOddKKBarnesNewtonCoordinates (base_coordinate other_coordinate opposite)
open MellinOddKKIntegerReplay (radial block)
open MellinOddKKIntegerAngular (denom)
open MellinOddKKDescendantFourLegFactor (scale)
noncomputable section

theorem basis (J:ℕ):RisingBasis J:=fun j _ k _=>base_coordinate j k

theorem absent (p i J d n:ℕ) (gap:n+2*d<J):block₀ p i J d n=0:=by
  rw [←MellinOddKKIntegerReplay.block_exact]
  apply MellinOddKKBandLimitedDescendant.forbidden _ _ _ _ _ (basis _) _ gap
  intro A k h;rw [other_coordinate];simp [opposite,Nat.choose_eq_zero_of_lt h]

def projected (M D n:ℕ) (z T A:ℚ):ℚ:=
  ∑j∈range (min M (2*D)+1),
    if n<M-j then 0 else coeff M D j z*(∑k∈range (j+1),outer A T M j k n)*
      ((M-j).factorial*opposite A n (M-j))

theorem markers (M D n:ℕ) (z T A:ℚ):marked M D n z T A=projected M D n z T A:=by
  unfold marked projected;apply sum_congr rfl;intro j hj;unfold projection;rw [other_coordinate]
  split_ifs with H
  · rw [opposite,Nat.choose_eq_zero_of_lt H,Nat.cast_zero,mul_zero,zero_mul,mul_zero,mul_zero,mul_zero]
  · ring

def physical (p i J d n:ℕ):ℚ:=
  let V:ℤ:=(p:ℤ)+4+2*i;let A:ℚ:=(V:ℚ)/2;let u:=((V:ℚ)-1)/2
  head₀ p i J*mag₀ A J d*∑r∈range (min d (J/2)+1),radial V J d r/denom J r*
    (scale u A J r*projected (J-2*r) (d-r) n (A+r) (u+r) (A+d))

theorem evaluated (p i J d n:ℕ):block p i J d n=physical p i J d n:=by
  rw [MellinOddKKBandLimitedDescendant.original p i J d n (basis J)]
  simp only [normal,physical,markers]

#print axioms absent
#print axioms evaluated
end
end AdS4CFT3.MellinOddKKPhysicalWardSpinBand
