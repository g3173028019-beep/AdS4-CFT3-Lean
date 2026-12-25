import AdS4CFT3.MellinOddKKThirdLowShellGroups
/-!
# Factored short reciprocal Vandermonde ratios in physical shell coordinates

The six live shifts in the third-lowest wave use c=z+D,a=z+M−D.
Both are held fixed, and only D enters the short complementary
denominators. These are exact reductions of the existing ratio
definition, with every Pochhammer length at most four.
-/
namespace AdS4CFT3.MellinOddKKThirdLowShortRatios
open MellinOddKKFourTiltRelativeProducts (R ladder)
open MellinOddKKReciprocalVandermondeShift (ratio)
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

def short (c a d:ℚ) (s k:ℕ):ℚ:=
  poch (c-k) k*poch (a+1/2) s*poch (c+a+d-1/2) (s-2*k)/
    (poch (a+1/2+d) (s-k)*poch (c+a-1/2) (s-k))

theorem transport (c a:ℚ) (D s k:ℕ) (K:k≤D):
    R (c-D-1/2) a D s k=short c a D s k:=by
  unfold R ratio short
  dsimp only
  rw [Nat.cast_sub K,
    show c-(D:ℚ)-1/2+1/2+(D-k)=c-k by ring,
    show c-(D:ℚ)-1/2+1/2+(a+1/2)+D-1=c+a-1/2 by ring,
    show c+a-1/2+(D:ℚ)=c+a+D-1/2 by ring]

theorem ladder0 (D:ℕ):ladder D 0=1:=by norm_num [ladder,poch]
theorem ladder1 (D:ℕ) (H:1≤D):ladder D 1=4/(D-1/2:ℚ):=by
  unfold ladder
  norm_num [poch,Nat.cast_sub H]
  ring_nf
theorem ladder2 (D:ℕ) (H:2≤D):ladder D 2=16/((D-3/2)*(D-1/2):ℚ):=by
  unfold ladder
  norm_num [poch,Nat.cast_sub H]
  ring_nf

#print axioms transport
end
end AdS4CFT3.MellinOddKKThirdLowShortRatios
