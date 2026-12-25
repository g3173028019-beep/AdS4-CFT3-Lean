import AdS4CFT3.MellinOddRRAllOddThirdRawRatio
import AdS4CFT3.MellinOddRRAllOddThirdTreeNormRatios
/-!
# Independent τ13 all-spin raw RR row

There are eight literal outer mixture components, with u=1.
Combining the coincident pole labels gives five reciprocal
kernels. The u=1 finite Vandermonde weights are essential;
using just the four u=0 components would give the incorrect
raw shell. This is the physical source before subtraction.
-/
namespace AdS4CFT3.MellinOddRRAllOddFourthRawRatio
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddHigherRawSpin (K mix c projectedPole)
open MellinOddRRAllOddBarnesCrossingKernel (aQ)
open MellinOddRRAllOddReciprocalProjector (B)
open MellinOddRRAllOddAbsoluteNormalization (ddFactor)
open MellinOddRRAllOddLowSpinExact (raw0)
open MellinOddRRAllOddThirdTreeNormRatios (three_shift)
open MellinOddRROddSevenTreeNormalization (shape)
noncomputable section

def poly (J:ℚ):ℚ:=192*J^8+9216*J^7+210895*J^6+2947356*J^5+27205578*J^4+
    168521904*J^3+681861225*J^2+1648348524*J+1819610960

def combination (J:ℚ):ℚ:=8640*poly J/
    ((J+1)*(J+2)*(J+3)*(J+4)*(J+5)*(J+6)*(J+7)*(J+8)*(J+9)*(J+10)*(J+11))

theorem combine (J:ℕ):
    (3376485/2)*poch 1 J/poch 11 (J+1)+1199835*poch 2 J/poch 10 (J+1)+
      691620*poch 3 J/poch 9 (J+1)+285192*poch 4 J/poch 8 (J+1)+
      55296*poch 5 J/poch 7 (J+1)=combination J:=by
  rw [show (1:ℚ)=((0:ℕ):ℚ)+1 by norm_num,show (11:ℚ)=((10:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 0 10 J (by decide),
    show (2:ℚ)=((1:ℕ):ℚ)+1 by norm_num,show (10:ℚ)=((9:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 1 9 J (by decide),
    show (3:ℚ)=((2:ℕ):ℚ)+1 by norm_num,show (9:ℚ)=((8:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 2 8 J (by decide),
    show (4:ℚ)=((3:ℕ):ℚ)+1 by norm_num,show (8:ℚ)=((7:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 3 7 J (by decide),
    show (5:ℚ)=((4:ℕ):ℚ)+1 by norm_num,show (7:ℚ)=((6:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 4 6 J (by decide)]
  unfold combination poly
  norm_num [poch,Nat.factorial]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp (disch:=positivity) <;> ring

theorem dd3:ddFactor 3=32768/1403325:=by
  norm_num [ddFactor,MellinOddRRAllOddAbsoluteNormalization.P,poch,Nat.factorial]

theorem K3:K 1=108056025/1073741824:=by
  norm_num [K,MellinOddRRAllOddResultRational.commonQ,MellinOddRRAllOddResultRational.half,
    MellinOddRRAllOddBarnesModePolynomial.pref,MellinOddRRAllOddResultRational.b,poch,Nat.factorial]

theorem projected (J:ℕ):rawSpin 3 (2*J)=
    2*(32768/1403325:ℚ)*(108056025/1073741824)*
      (poch (13/2) (2*J)^2/poch 12 (2*(2*J)))*combination (2*J:ℕ):=by
  have E:=MellinOddRRAllOddHigherRawSpin.exact 1 J
  rw [E,dd3,K3]
  unfold projectedPole mix c aQ B MellinOddRRAllOddResultRational.b
    MellinOddRRAllOddBarnesModePolynomial.C MellinOddRRAllOddBarnesOuterHigher.T
  norm_num [sum_range_succ,sum_range_zero,poch,Nat.factorial,Nat.choose]
  have H:=combine (2*J)
  norm_num [poch] at H
  linear_combination 2*(32768/1403325:ℚ)*(108056025/1073741824)*(poch (13/2) (2*J)^2/poch 12 (2*(2*J)))*H

def ratio (J:ℚ):ℚ:=5*(2*J+7)*(2*J+9)*(2*J+11)*poly J/
    (10752*(J+2)*(J+3)*(J+4)^2*(J+5)*(J+6)*(J+7)*(J+8)*(J+9)*(J+10)*(J+11))

theorem coefficient {J:ℚ} (H:0≤J):
    2*(32768/1403325:ℚ)*(108056025/1073741824)*
      ((((7/2+J)*(9/2+J)*(11/2+J))/((7/2)*(9/2)*(11/2)))^2)*
      (332640/((2*J+6)*(2*J+7)*(2*J+8)*(2*J+9)*(2*J+10)*(2*J+11)))*combination J=
      7560*ratio J/((J+1)*(J+3)*(J+5)):=by
  unfold combination ratio
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  field_simp (disch:=positivity) <;> ring

theorem exact (l:ℕ):rawSpin 3 (2*l)=rawSpin 0 (2*l)*ratio (2*l:ℕ):=by
  rw [projected,raw0]
  let J:=2*l
  have E:poch (13/2) J=poch (7/2) J*((7/2+(J:ℚ))*(9/2+(J:ℚ))*(11/2+(J:ℚ))/((7/2)*(9/2)*(11/2))):=by
    rw [show (13/2:ℚ)=7/2+3 by norm_num,three_shift (by norm_num:0<(7/2:ℚ))]
    ring
  have D:poch 12 (2*J)=poch 6 (2*J)*(6+(2*J:ℕ))*(7+(2*J:ℕ))*(8+(2*J:ℕ))*(9+(2*J:ℕ))*(10+(2*J:ℕ))*(11+(2*J:ℕ))/332640:=by
    rw [show (12:ℚ)=9+3 by norm_num,three_shift (by norm_num:0<(9:ℚ)),
      show (9:ℚ)=6+3 by norm_num,three_shift (by norm_num:0<(6:ℚ))]
    ring
  change 2*(32768/1403325:ℚ)*(108056025/1073741824)*(poch (13/2) J^2/poch 12 (2*J))*
    combination J=7560*shape J*ratio J
  rw [E,D]
  have H:=coefficient (J:=(J:ℚ)) (by positivity)
  have Q:poch (7/2) J≠0:=(MellinOddKKPrimaryAngularNormalization.positive (by norm_num) _).ne'
  have R:poch 6 (2*J)=4^J*poch 3 J*poch (7/2) J:=by
    rw [show (6:ℚ)=2*3 by norm_num,MellinOddRROddSevenBarnesCrossing.duplication]
    norm_num
  unfold shape
  have S:poch (7/2) J/(4^J*poch 3 J*((J:ℚ)+1)*(J+3)*(J+5))=
     (poch (7/2) J^2/poch 6 (2*J))/(((J:ℚ)+1)*(J+3)*(J+5)):=by rw [R];field_simp [Q] <;> ring
  rw [S]
  have T:=congrArg (fun x:ℚ=>x*(poch (7/2) J^2/poch 6 (2*J))) H
  convert T using 1 <;> push_cast <;> simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,inv_inv] <;> ring

#print axioms exact
end
end AdS4CFT3.MellinOddRRAllOddFourthRawRatio
