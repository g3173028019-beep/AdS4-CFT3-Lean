import AdS4CFT3.MellinOddKKSameSpinTopRoot
/-!
# Scalar evaluation of the exact isolated highest physical wave

The polynomial evaluation in the all-depth same-spin theorem is
a short falling Pochhammer. Replacing it by the corresponding
scalar recurrence lets the exact original Ward readout use only
depth-bounded rational products, without polynomial objects.
-/
namespace AdS4CFT3.MellinOddKKScalarTopRoot
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSameSpinTopRoot (topMark endpoint)
open MellinOddKKMarkedShellTopRoot (numerator node)
open MellinOddKKCollinearTopRoot (point)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

def falling (x:ℚ):ℕ→ℚ
  | 0=>1
  | n+1=>falling x n*(x-n)

theorem falling_exact (x:ℚ) (n:ℕ):
    (descPochhammer ℚ n).eval x=falling x n:=by
  induction n with
  | zero=>simp [falling]
  | succ n ih=>rw [descPochhammer_succ_eval,falling,ih]

def scalar (A:ℚ) (J d:ℕ):ℚ:=
  let s:=J-2*d;let x:=1-2*(A+d+s)-((J-s:ℕ):ℚ)
  (-1:ℚ)^J*(∑j∈range (min J (2*d)+1),coeff J d j A*falling x (J-j-s)*
    poch (A+d+s+x) j)/falling x (J-s)

theorem scalar_exact (A:ℚ) (J d:ℕ):scalar A J d=topMark A J d:=by
  unfold scalar topMark numerator node point
  simp only [falling_exact]

def computed (p i j d:ℕ):ℚ:=
  let A:=a₀ (p:ℚ)+i;let J:=2*j
  head₀ p i J*clipped A J d*endpoint A J d*scalar A J d

theorem exact (p i j d:ℕ) (hp:1<(p:ℚ)):computed p i j d=transfer p i (2*j) d (2*j):=by
  rw [MellinOddKKSameSpinTopRoot.actual p i j d hp]
  unfold computed
  dsimp only
  have E:((↑((p:ℤ)+4+2*i):ℚ)/2)=a₀ (p:ℚ)+i:=by unfold a₀;push_cast;ring
  rw [E,scalar_exact]

#print axioms exact
end
end AdS4CFT3.MellinOddKKScalarTopRoot
