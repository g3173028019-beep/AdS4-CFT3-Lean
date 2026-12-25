import AdS4CFT3.MellinOddKKRegularSpinRationalMarks
/-!
# Exact charge-generic rational function of the regular incoming spin

Every regular physical spin-transfer at J≥2d and downward
displacement k≤d is now one rational function of J, with all
finite summation counts fixed by d,k. The original physical
absolute head and regular radial factors are preserved. The
symbolic expression is not extrapolated into clipped spins;
those remain covered by the all-clipped exact algorithm.
-/
namespace AdS4CFT3.MellinOddKKRegularSpinRationalTransfer
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKRegularSpinRationalMarks (fall fall_exact rowRational)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKAllDepthShortPhysicalTransfer (shortTransfer)
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

def envelope (A J:ℚ) (d:ℕ):ℚ:=
    4^d*poch A d^2*poch (A+J-d+1/2) d/
      ((d.factorial:ℚ)*poch (2*A+J-1/2) d*poch (A+J-d) d)

theorem envelope_exact (A:ℚ) (J d:ℕ) (H:2*d≤J):
    clipped A J d=envelope A J d:=by
  unfold clipped MellinOddKKGeneralRadialEnvelopeFactor.closed envelope
  rw [ite_eq_left H]
  dsimp only
  rw [Nat.cast_sub H]
  push_cast
  rw [show A+(d:ℚ)+((J:ℚ)-2*d)=A+J-d by ring]

def radial (A J:ℚ) (d r:ℕ):ℚ:=
  (-1:ℚ)^r*poch (3/2-2*A-J-d) r*poch (-(d:ℚ)) r/
    (poch (1/2+J-r) r*(r.factorial:ℚ))

def scale (A J:ℚ) (r:ℕ):ℚ:=
    fall J (2*r)*poch (A-1/2) r/(4^r*poch A r^3)

theorem scale_exact (A:ℚ) (J r:ℕ) (R:2*r≤J):
    scaleFactor A J r=scale A J r:=by
  unfold scaleFactor scale
  rw [fall_exact R]

def wave (A J:ℚ) (d k:ℕ):ℚ:=
  envelope A J d*∑r∈range (k+1),
    radial A J d r*scale A J r*rowRational (A+r) (J-2*r) (d-r) (k-r)

theorem exact (A:ℚ) (j d k:ℕ) (H:d≤j) (K:k≤d):
    shortTransfer A (2*j) d (2*(j-k))=wave A (2*j:ℕ) d k:=by
  let J:=2*j;let L:=2*(j-k)
  have JH:2*d≤J:=by unfold J;omega
  have C:(J-L)/2=k:=by unfold J L;omega
  change shortTransfer A J d L=wave A J d k
  unfold shortTransfer wave
  rw [envelope_exact A J d JH,C,min_eq_right K]
  congr 1
  apply sum_congr rfl
  intro r hr
  have R:r≤k:=by have:=mem_range.mp hr;omega
  have RJ:2*r≤J:=by omega
  have RD:2*(d-r)≤J-2*r:=by omega
  have RK:k-r≤d-r:=by omega
  have E:J-2*r-2*(k-r)=L:=by unfold J L;omega
  rw [scale_exact A J r RJ]
  have T:=MellinOddKKRegularSpinRationalMarks.row_exact (A+r) (J-2*r) (d-r) (k-r) RD RK
  rw [E,Nat.cast_sub RJ] at T
  push_cast at T
  rw [T]
  rfl

theorem actual (p i j d k:ℕ) (hp:1<(p:ℚ)) (H:d≤j) (K:k≤d):
    transfer p i (2*j) d (2*(j-k))=
      head₀ p i (2*j)*wave (a₀ p+i) (2*j:ℕ) d k:=by
  rw [MellinOddKKAllDepthShortPhysicalTransfer.actual p i j d (j-k) hp (by omega),
    exact _ j d k H K]

#print axioms actual
end
end AdS4CFT3.MellinOddKKRegularSpinRationalTransfer
