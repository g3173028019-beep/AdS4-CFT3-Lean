import AdS4CFT3.MellinOddKKGeneralObservationDifference
import AdS4CFT3.MellinOddKKNearLowestBetaRatios
/-!
# The first two original near-lowest observations share one exact factor

The displacement-zero term has only the highest Newton marker.
At displacement one, the added lower mark is a balanced odd
beta difference and therefore zero; the unit tilt of the
remaining even mark leaves its symmetric difference unchanged.
The first two observations are thus exactly equal at every
non-clipped radial depth, before collinear inversion.
-/
namespace AdS4CFT3.MellinOddKKNearLowestObservationCommon
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (observed)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKGeneralObservationDifference (mark)
open MellinOddKKShiftedBetaLowTilt (e0)
noncomputable section

def base (z:ℚ) (M D:ℕ):ℚ:=
  let a:=z+D+(M-2*D:ℕ)
  coeff M D (2*D) z*e0 (z-1/2) a D

theorem sum0 {z:ℚ} (hz:1/2<z) (m D:ℕ) (H:D≤m):
    observed z (2*m) D 0=mark z (2*m) D 0 0:=by
  rw [MellinOddKKGeneralObservationDifference.exact hz m D 0 H]
  simp only [Nat.zero_min,Nat.zero_add,range_one,sum_singleton,Nat.add_zero,Nat.sub_zero,Nat.sub_self]

theorem sum1 {z:ℚ} (hz:1/2<z) (m D:ℕ) (H:D≤m) (D0:0<D):
    observed z (2*m) D 1=mark z (2*m) D 1 1+mark z (2*m) D 1 0:=by
  rw [MellinOddKKGeneralObservationDifference.exact hz m D 1 H,min_eq_left (by omega:1≤2*D)]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
  rw [show 2*D-(2*D-1)=1 by omega,show 2*D-(2*D-1+1)=0 by omega]

theorem sum2 {z:ℚ} (hz:1/2<z) (m D:ℕ) (H:D≤m) (D0:0<D):
    observed z (2*m) D 2=
      mark z (2*m) D 2 2+mark z (2*m) D 2 1+mark z (2*m) D 2 0:=by
  rw [MellinOddKKGeneralObservationDifference.exact hz m D 2 H,min_eq_left (by omega:2≤2*D)]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
  rw [show 2*D-(2*D-2)=2 by omega,show 2*D-(2*D-2+1)=1 by omega,
    show 2*D-(2*D-2+2)=0 by omega]

theorem zero {z:ℚ} (hz:1/2<z) (m D:ℕ) (H:D≤m):
    observed z (2*m) D 0=base z (2*m) D:=by
  rw [sum0 hz m D H]
  unfold mark base
  dsimp only
  norm_num only [Nat.sub_zero,Nat.descFactorial_zero,Nat.cast_zero,Nat.cast_one,add_zero,
    mul_one,poch,div_one]
  rw [MellinOddKKNearLowestBetaRatios.symmetric (by linarith:0<z-1/2) (by positivity)]

theorem first {z:ℚ} (hz:1/2<z) (m D:ℕ) (H:D≤m) (D0:0<D):
    observed z (2*m) D 1=base z (2*m) D:=by
  rw [sum1 hz m D H D0]
  unfold mark base
  dsimp only
  norm_num only [Nat.sub_zero,Nat.descFactorial_zero,Nat.cast_zero,Nat.cast_one,add_zero,
    mul_one,poch,div_one]
  let a:=z+D+(2*m-2*D:ℕ)
  have Z:0<a:=by unfold a;positivity
  have O:MellinOddKKBetaShiftedDifference.shifted (z-1/2) (a+1) (a+1) (2*D-1)=0:=by
    rw [show 2*D-1=2*(D-1)+1 by omega]
    exact MellinOddKKBetaDifferenceParity.odd (by linarith) (by positivity) _
  change _=coeff (2*m) D (2*D) z*e0 (z-1/2) a D
  rw [O,mul_zero,zero_add,MellinOddKKShiftedBetaLowTilt.one_even (by linarith:0<z-1/2) Z D]

#print axioms zero
#print axioms first
end
end AdS4CFT3.MellinOddKKNearLowestObservationCommon
