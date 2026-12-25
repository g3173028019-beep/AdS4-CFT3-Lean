import AdS4CFT3.MellinOddKKAllClippedMarkDifference
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# All-spin all-depth physical Ward transfer with short angular support

Use the original exact clipped radial normalization and signed
inverse; only the true inner observation is evaluated in the
new arbitrary-tilt form. The retained markers have support
C=min(M,2D), their displacement support is min(x,C)+1, and the
angular beta shift depends only on that displacement. All
original low-spin clipped cases are included. There is no
angular sum over the growing incoming spin. The finite outer
radial sums are retained exactly, not assumed to collapse.
-/
namespace AdS4CFT3.MellinOddKKAllDepthShortPhysicalTransfer
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (observed readout)
open MellinOddKKFactoredLiveMark (angular live)
open MellinOddKKAllClippedMarkDifference (clippedMark)
open MellinOddKKFiniteEnvelopeInverse (inverse)
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKChargeReadout (a₀ head₀)
noncomputable section

def observation (z:ℚ) (M D x:ℕ):ℚ:=
    let C:=min M (2*D)
    ∑u∈range (min x C+1),clippedMark z M D x (C-(C-x+u))

theorem observation_exact {z:ℚ} (hz:1/2<z) (m D x:ℕ):
    observed z (2*m) D x=observation z (2*m) D x:=by
  let M:=2*m;let s:=M-2*D;let a:=z+D+s;let C:=min M (2*D)
  have S:M-s=C:=by unfold s C;omega
  change observed z M D x=_
  unfold observed angular observation
  dsimp only
  rw [S,Finset.sum_div]
  apply sum_congr rfl
  intro u hu
  have U:u≤min x C:=by have:=mem_range.mp hu;omega
  let j:=C-x+u
  let h:=C-j
  have J:j≤C:=by unfold j;omega
  have HH:h≤C:=by unfold h;omega
  have HX:h≤x:=by unfold h j;omega
  have E:C-h=j:=by unfold h;omega
  have T:=MellinOddKKAllClippedMarkDifference.exact hz m D x h HH HX
  dsimp only at T
  change live (z+D) (z-1/2) z s M M D (C-h) x/poch (2*a+x) C=clippedMark z M D x h at T
  rw [E] at T
  exact T

def row (z:ℚ) (M D L:ℕ):ℚ:=inverse (z+D) (M-2*D) L (observation z M D)

theorem row_exact {z:ℚ} (hz:1/2<z) (m D L:ℕ):
    readout z (2*m) D L=row z (2*m) D L:=by
  unfold readout row
  rw [show observed z (2*m) D=observation z (2*m) D by
    funext x;exact observation_exact hz m D x]

def shortTransfer (A:ℚ) (J d L:ℕ):ℚ:=
    clipped A J d*∑r∈range (min d ((J-L)/2)+1),
      radialFactor A J d r*scaleFactor A J r*row (A+r) (J-2*r) (d-r) L

theorem normalized {A:ℚ} (hA:1/2<A) (j d L:ℕ):
    direct A (2*j) d L=shortTransfer A (2*j) d L:=by
  unfold direct shortTransfer
  congr 1
  apply sum_congr rfl
  intro r hr
  have R:r≤j:=by have:=mem_range.mp hr;omega
  rw [show 2*j-2*r=2*(j-r) by omega,row_exact (by linarith [Nat.cast_nonneg (α:=ℚ) r])]

theorem actual (p i j d l:ℕ) (hp:1<(p:ℚ)) (L:l≤j):
    transfer p i (2*j) d (2*l)=
      head₀ p i (2*j)*shortTransfer (a₀ p+i) (2*j) d (2*l):=by
  rw [MellinOddKKPrunedShellPhysicalTransfer.actual_in_band p i j d (2*l) hp (by omega),
    normalized (by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i])]

#print axioms observation_exact
#print axioms actual
end
end AdS4CFT3.MellinOddKKAllDepthShortPhysicalTransfer
