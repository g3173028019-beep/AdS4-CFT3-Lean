import AdS4CFT3.MellinOddKKNearLowestObservationCommon
import AdS4CFT3.MellinOddKKPhysicalTopThreeMarks
/-!
# Exact displacement-two observation, sharing the symmetric even factor

The three surviving original angular marks have beta tilts
0,1,2 and the corresponding shifted degree. Their proven
binomial/physical-marker ratios and beta ratios reduce the
complete observation to one common rising product times a
short rational expression. No individual angular nodes remain.
-/
namespace AdS4CFT3.MellinOddKKNearLowestObservationSecond
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (observed)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKGeneralObservationDifference (mark)
open MellinOddKKShiftedBetaLowTilt (e0)
open MellinOddKKBetaShiftedDifference (shifted)
open MellinOddKKNearLowestBetaRatios (two_factor odd_factor lower_factor)
open MellinOddKKNewtonTopThreeRatios (numerator)
open MellinOddKKNearLowestObservationCommon (base)
noncomputable section

def physicalFactor (z:ℚ) (M D:ℕ):ℚ:=
  let a:=z+M-D;let u:=z-1/2
  two_factor u a D-
    (D:ℚ)*2/(2*a+2)*odd_factor u a D+
    numerator z M D/(((M:ℚ)-2*D+1)*((M:ℚ)-2*D+2))*
      (2/((2*a+2)*(2*a+3)))*lower_factor u a D

theorem exact {z:ℚ} (hz:1/2<z) (m D:ℕ) (H:D≤m) (D0:0<D):
    observed z (2*m) D 2=base z (2*m) D*physicalFactor z (2*m) D:=by
  let M:=2*m;let a:=z+D+(M-2*D:ℕ);let u:=z-1/2
  have MD:2*D≤M:=by unfold M;omega
  have a0:0<a:=by unfold a;positivity
  have u0:0<u:=by unfold u;linarith
  have z0:0<z:=by linarith
  rw [MellinOddKKNearLowestObservationCommon.sum2 hz m D H D0]
  change mark z M D 2 2+mark z M D 2 1+mark z M D 2 0=_
  unfold mark
  dsimp only
  norm_num only [Nat.sub_zero,show Nat.descFactorial 2 2=2 by decide,
    show Nat.descFactorial 2 1=2 by decide,Nat.descFactorial_zero,Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat,add_zero,mul_one,poch,div_one]
  have B2:shifted u (a+2) (a+2) (2*D-2)=e0 u a D*lower_factor u a D:=by
    obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:D≠0)
    rw [show 2*(d+1)-2=2*d by omega]
    exact MellinOddKKNearLowestBetaRatios.zero_even_lower u0 a0 d
  have B1:shifted u (a+2) (a+1) (2*D-1)=e0 u a D*odd_factor u a D:=by
    obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:D≠0)
    rw [show 2*(d+1)-1=2*d+1 by omega,show a+2=a+1+1 by ring]
    exact MellinOddKKNearLowestBetaRatios.one_odd_lower u0 a0 d
  have B0:=MellinOddKKNearLowestBetaRatios.two_even u0 a0 D
  change coeff M D (2*D-2) z*2/((2*a+2+1)*(2*a+2))*shifted u (a+2) (a+2) (2*D-2)+
    coeff M D (2*D-1) z*2/(2*a+2)*shifted u (a+2) (a+1) (2*D-1)+
    coeff M D (2*D) z*shifted u (a+2) a (2*D)=_
  rw [B2,B1,B0,MellinOddKKPhysicalTopThreeMarks.mark_one z0 M D MD D0,
    MellinOddKKPhysicalTopThreeMarks.mark_two z0 M D MD D0]
  unfold base physicalFactor
  dsimp only
  have E:a=z+(M:ℚ)-D:=by unfold a;rw [Nat.cast_sub MD];push_cast;ring
  change _=coeff M D (2*D) z*e0 u a D*
    (two_factor u (z+M-D) D-D*2/(2*(z+M-D)+2)*odd_factor u (z+M-D) D+
      numerator z M D/(((M:ℚ)-2*D+1)*((M:ℚ)-2*D+2))*
      (2/((2*(z+M-D)+2)*(2*(z+M-D)+3)))*lower_factor u (z+M-D) D)
  rw [←E]
  ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKNearLowestObservationSecond
