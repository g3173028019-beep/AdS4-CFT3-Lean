import AdS4CFT3.MellinOddKKShiftedBetaLowTilt
import AdS4CFT3.MellinOddKKGeneralObservationDifference
/-!
# Physical live marked column for each of the first three observations

For x≤2 all surviving marks have h≤x. Their inner angular
sum is therefore exactly one of the closed symmetric,
unit-tilted, or twice-tilted beta differences. The finite
outer sum uses at most three terms irrespective of spin or
radial depth. No fit or continuation of the fixed-depth table.
-/
namespace AdS4CFT3.MellinOddKKLowTiltPhysicalMark
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBetaShiftedDifference (shifted)
open MellinOddKKShiftedBetaLowTilt (e0 e2 o1)
open MellinOddKKGeneralObservationDifference (mark)
open MellinOddKKBandLimitedDescendant (coeff)
noncomputable section

def small (u v:ℚ) (n t:ℕ):ℚ:=
  let d:=n/2
  if t=0 then
    if n%2=0 then poch (1/2) d*poch (u+v+d) d/
      (4^d*poch (u+1/2) d*poch (v+1/2) d) else 0
  else if t=1 then
    if n%2=0 then e0 u v d else o1 u v d
  else
    if n%2=0 then (2*v+1)/(2*(v+1))*(e0 u v d+e2 u v d)
    else (2*v+1)/(v+1)*o1 u v d

theorem exact {u v:ℚ} (hu:0<u) (hv:0<v) (n t:ℕ) (T:t≤2):
    shifted u (v+t) v n=small u v n t:=by
  have E:n=2*(n/2)∨n=2*(n/2)+1:=by omega
  interval_cases t
  · norm_num only [Nat.cast_zero,add_zero,small,ite_true]
    split_ifs with H
    · conv_lhs=>rw [show n=2*(n/2) by omega]
      exact MellinOddKKBetaShiftedDifference.even_exact hu hv _
    · conv_lhs=>rw [show n=2*(n/2)+1 by omega]
      exact MellinOddKKBetaDifferenceParity.odd hu hv _
  · norm_num only [Nat.cast_one,small,one_ne_zero,ite_false,ite_true]
    split_ifs with H
    · conv_lhs=>rw [show n=2*(n/2) by omega]
      exact MellinOddKKShiftedBetaLowTilt.one_even hu hv _
    · conv_lhs=>rw [show n=2*(n/2)+1 by omega]
      exact MellinOddKKShiftedBetaLowTilt.one_odd hu hv _
  · norm_num only [Nat.cast_ofNat,small,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false]
    split_ifs with H
    · conv_lhs=>rw [show n=2*(n/2) by omega]
      exact MellinOddKKShiftedBetaLowTilt.two_even hu hv _
    · conv_lhs=>rw [show n=2*(n/2)+1 by omega]
      exact MellinOddKKShiftedBetaLowTilt.two_odd hu hv _

def reducedMark (z:ℚ) (M D x h:ℕ):ℚ:=
  let a:=z+D+(M-2*D:ℕ);let j:=2*D-h
  coeff M D j z*(x.descFactorial h:ℚ)/poch (2*a+x) h*
    small (z-1/2) (a+h) j (x-h)

theorem mark_exact {z:ℚ} (hz:1/2<z) (M D x h:ℕ) (X:x≤2) (H:h≤x):
    mark z M D x h=reducedMark z M D x h:=by
  unfold mark reducedMark
  dsimp only
  let a:=z+D+(M-2*D:ℕ)
  have Z:0<a+h:=by unfold a;positivity
  have E:a+(h:ℚ)+((x-h:ℕ):ℚ)=a+x:=by rw [Nat.cast_sub H];ring
  change coeff M D (2*D-h) z*(x.descFactorial h:ℚ)/poch (2*a+x) h*
    shifted (z-1/2) (a+x) (a+h) (2*D-h)=_
  rw [←E,exact (by linarith:0<z-1/2) Z (2*D-h) (x-h) (by omega)]

def observation (z:ℚ) (M D x:ℕ):ℚ:=
  ∑u∈range (min x (2*D)+1),reducedMark z M D x (2*D-(2*D-x+u))

theorem observed_exact {z:ℚ} (hz:1/2<z) (m D x:ℕ) (HD:D≤m) (X:x≤2):
    MellinOddKKPrunedShellNormalizedReadout.observed z (2*m) D x=observation z (2*m) D x:=by
  rw [MellinOddKKGeneralObservationDifference.exact hz m D x HD]
  unfold observation
  apply sum_congr rfl;intro u hu
  have U:u≤min x (2*D):=by have:=mem_range.mp hu;omega
  rw [mark_exact hz _ _ _ _ X (by omega)]

#print axioms observed_exact
end
end AdS4CFT3.MellinOddKKLowTiltPhysicalMark
