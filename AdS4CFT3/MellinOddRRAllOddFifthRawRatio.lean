import AdS4CFT3.MellinOddRRAllOddFourthRawRatio
import AdS4CFT3.MellinOddRRAllOddFourthTreeNormRatios
/-!
# Independently measured τ15 raw RR spin at every even spin

The original u=2 twelve-mode finite Vandermonde mixture has
six coincident reciprocal labels. The exact absolute source
ratio follows from the proven finite inverse before any
physical Ward descendant subtraction.
-/
namespace AdS4CFT3.MellinOddRRAllOddFifthRawRatio
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddHigherRawSpin (K mix c projectedPole)
open MellinOddRRAllOddBarnesCrossingKernel (aQ)
open MellinOddRRAllOddReciprocalProjector (B)
open MellinOddRRAllOddAbsoluteNormalization (ddFactor)
open MellinOddRRAllOddLowSpinExact (raw0)
open MellinOddRRAllOddFourthTreeNormRatios (four_shift)
open MellinOddRROddSevenTreeNormalization (shape)
noncomputable section

def poly (J:ℚ):ℚ:=57*J^10+3990*J^9+132745*J^8+2741480*J^7+38666471*J^6+
  387111830*J^5+2776708745*J^4+14075094740*J^3+48324200767*J^2+101901644250*J+100828774980

def combination (J:ℚ):ℚ:=241920*poly J/
    ((J+1)*(J+2)*(J+3)*(J+4)*(J+5)*(J+6)*(J+7)*(J+8)*(J+9)*(J+10)*(J+11)*(J+12)*(J+13))

theorem combine (J:ℕ):
    (71923005/4)*poch 1 J/poch 13 (J+1)+13049505*poch 2 J/poch 12 (J+1)+
      8376900*poch 3 J/poch 11 (J+1)+4489920*poch 4 J/poch 10 (J+1)+
      1755360*poch 5 J/poch 9 (J+1)+328320*poch 6 J/poch 8 (J+1)=combination J:=by
  rw [show (1:ℚ)=((0:ℕ):ℚ)+1 by norm_num,show (13:ℚ)=((12:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 0 12 J (by decide),
    show (2:ℚ)=((1:ℕ):ℚ)+1 by norm_num,show (12:ℚ)=((11:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 1 11 J (by decide),
    show (3:ℚ)=((2:ℕ):ℚ)+1 by norm_num,show (11:ℚ)=((10:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 2 10 J (by decide),
    show (4:ℚ)=((3:ℕ):ℚ)+1 by norm_num,show (10:ℚ)=((9:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 3 9 J (by decide),
    show (5:ℚ)=((4:ℕ):ℚ)+1 by norm_num,show (9:ℚ)=((8:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 4 8 J (by decide),
    show (6:ℚ)=((5:ℕ):ℚ)+1 by norm_num,show (8:ℚ)=((7:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 5 7 J (by decide)]
  unfold combination poly
  norm_num [poch,Nat.factorial]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp (disch:=positivity) <;> ring

theorem dd4:ddFactor 4=32768/54729675:=by
  norm_num [ddFactor,MellinOddRRAllOddAbsoluteNormalization.P,poch,Nat.factorial]

theorem K4:K 2=18261468225/68719476736:=by
  norm_num [K,MellinOddRRAllOddResultRational.commonQ,MellinOddRRAllOddResultRational.half,
    MellinOddRRAllOddBarnesModePolynomial.pref,MellinOddRRAllOddResultRational.b,poch,Nat.factorial]

theorem projected (J:ℕ):rawSpin 4 (2*J)=
    2*(32768/54729675:ℚ)*(18261468225/68719476736)*
      (poch (15/2) (2*J)^2/poch 14 (2*(2*J)))*combination (2*J:ℕ):=by
  have E:=MellinOddRRAllOddHigherRawSpin.exact 2 J
  rw [E,dd4,K4]
  unfold projectedPole mix c aQ B MellinOddRRAllOddResultRational.b
    MellinOddRRAllOddBarnesModePolynomial.C MellinOddRRAllOddBarnesOuterHigher.T
  norm_num [sum_range_succ,sum_range_zero,poch,Nat.factorial,Nat.choose]
  have H:=combine (2*J)
  norm_num [poch] at H
  linear_combination 2*(32768/54729675:ℚ)*(18261468225/68719476736)*(poch (15/2) (2*J)^2/poch 14 (2*(2*J)))*H

def ratio (J:ℚ):ℚ:=5*(2*J+7)*(2*J+9)*(2*J+11)*(2*J+13)*poly J/
    (12288*(J+2)*(J+3)*(J+4)^2*(J+5)*(J+6)^2*(J+7)*(J+8)*(J+9)*(J+10)*(J+11)*(J+12)*(J+13))

theorem coefficient {J:ℚ} (H:0≤J):
    2*(32768/54729675:ℚ)*(18261468225/68719476736)*
      ((((7/2+J)*(9/2+J)*(11/2+J)*(13/2+J))/((7/2)*(9/2)*(11/2)*(13/2)))^2)*
      (51891840/((2*J+6)*(2*J+7)*(2*J+8)*(2*J+9)*(2*J+10)*(2*J+11)*(2*J+12)*(2*J+13)))*combination J=
      7560*ratio J/((J+1)*(J+3)*(J+5)):=by
  unfold combination ratio
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  field_simp (disch:=positivity) <;> ring

theorem exact (l:ℕ):rawSpin 4 (2*l)=rawSpin 0 (2*l)*ratio (2*l:ℕ):=by
  rw [projected,raw0]
  let J:=2*l
  have E:poch (15/2) J=poch (7/2) J*((7/2+(J:ℚ))*(9/2+(J:ℚ))*(11/2+(J:ℚ))*(13/2+(J:ℚ))/((7/2)*(9/2)*(11/2)*(13/2))):=by
    rw [show (15/2:ℚ)=7/2+4 by norm_num,four_shift (by norm_num:0<(7/2:ℚ))]
    ring
  have D:poch 14 (2*J)=poch 6 (2*J)*(6+(2*J:ℕ))*(7+(2*J:ℕ))*(8+(2*J:ℕ))*(9+(2*J:ℕ))*(10+(2*J:ℕ))*(11+(2*J:ℕ))*(12+(2*J:ℕ))*(13+(2*J:ℕ))/51891840:=by
    rw [show (14:ℚ)=10+4 by norm_num,four_shift (by norm_num:0<(10:ℚ)),
      show (10:ℚ)=6+4 by norm_num,four_shift (by norm_num:0<(6:ℚ))]
    ring
  change 2*(32768/54729675:ℚ)*(18261468225/68719476736)*(poch (15/2) J^2/poch 14 (2*J))*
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
end AdS4CFT3.MellinOddRRAllOddFifthRawRatio
