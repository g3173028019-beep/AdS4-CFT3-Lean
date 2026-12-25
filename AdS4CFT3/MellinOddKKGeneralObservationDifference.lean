import AdS4CFT3.MellinOddKKGeneralLiveMarkDifference
import AdS4CFT3.MellinOddKKBetaDifferenceParity
/-!
# Original shell observation as a sum of shifted beta differences

Exactly min(x,2D)+1 surviving marks contribute. The common
large denominator is canceled mark by mark, and the second
beta tilt is at most x. Thus near the lower spin edge only
a bounded number of shifted-beta families are required,
regardless of the actual radial depth and spin.
-/
namespace AdS4CFT3.MellinOddKKGeneralObservationDifference
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (observed)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKBetaShiftedDifference (shifted)
open MellinOddKKFactoredLiveMark (angular live)
noncomputable section

def mark (z:ℚ) (M D x h:ℕ):ℚ:=
  let a:=z+D+(M-2*D:ℕ);let j:=2*D-h
  coeff M D j z*(x.descFactorial h:ℚ)/poch (2*a+x) h*
    shifted (z-1/2) (a+x) (a+h) j

theorem exact {z:ℚ} (hz:1/2<z) (m D x:ℕ) (HD:D≤m):
    observed z (2*m) D x=
      ∑u∈range (min x (2*D)+1),mark z (2*m) D x (2*D-(2*D-x+u)):=by
  let M:=2*m;let s:=M-2*D;let a:=z+D+s
  have H:2*D≤M:=by unfold M;omega
  change observed z M D x=_
  unfold observed angular
  dsimp only
  rw [min_eq_right H,show M-s=2*D by unfold s;omega,Finset.sum_div]
  apply sum_congr rfl
  intro u hu
  have U:u≤min x (2*D):=by have:=mem_range.mp hu;omega
  let j:=2*D-x+u
  let h:=2*D-j
  have J:j≤2*D:=by unfold j;omega
  have HH:h≤2*D:=by unfold h;omega
  have E:2*D-h=j:=by unfold h;omega
  have T:=MellinOddKKGeneralLiveMarkDifference.normalized hz m D x h HD HH
  dsimp only at T
  rw [E] at T
  change _=mark z M D x h
  unfold mark
  rw [E]
  exact T

/-- For an even balanced-offset term the entire inner angular sum
is a finite rising product, with no angle-node enumeration. -/
theorem balanced_even {z:ℚ} (hz:1/2<z) (m D x k:ℕ)
    (HD:D≤m) (H:2*D-x=2*k):
    let M:=2*m;let a:=z+D+(M-2*D:ℕ)
    mark z M D x x=coeff M D (2*k) z*(x.descFactorial x:ℚ)/
      poch (2*a+x) x*
      (poch (1/2) k*poch (z-1/2+(a+x)+k) k/
        (4^k*poch z k*poch (a+x+1/2) k)):=by
  dsimp only
  unfold mark
  dsimp only
  rw [H,MellinOddKKBetaShiftedDifference.even_exact (by linarith:0<z-1/2)
    (by positivity:0<z+(D:ℚ)+(↑(2*m-2*D):ℚ)+x),
    show z-1/2+1/2=z by ring]

theorem balanced_odd {z:ℚ} (hz:1/2<z) (m D x k:ℕ)
    (H:2*D-x=2*k+1):
    mark z (2*m) D x x=0:=by
  unfold mark
  dsimp only
  rw [H,MellinOddKKBetaDifferenceParity.odd (by linarith:0<z-1/2)
    (by positivity:0<z+(D:ℚ)+(↑(2*m-2*D):ℚ)+x),mul_zero]

#print axioms exact
#print axioms balanced_even
#print axioms balanced_odd
end
end AdS4CFT3.MellinOddKKGeneralObservationDifference
