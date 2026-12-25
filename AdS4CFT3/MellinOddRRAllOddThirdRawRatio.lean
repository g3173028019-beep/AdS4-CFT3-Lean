import AdS4CFT3.MellinOddRRAllOddHigherRawSpin
import AdS4CFT3.MellinOddRRAllOddIntegerPoleRatio
import AdS4CFT3.MellinOddRRAllOddLowSpinExact
import AdS4CFT3.MellinOddKKAbsoluteLeadingFormula
/-!
# Independently evaluated τ11 RR raw spin relative to the first odd shell

The true all-r finite outer mixture at r=2 has four
reciprocal factors, c=9,8,7,6. Inverting each physical
collinear kernel gives an exact degree-six rational
polynomial for the raw spin. Lower-shell physical
descendants still have to be subtracted from this row.
-/
namespace AdS4CFT3.MellinOddRRAllOddThirdRawRatio
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddHigherRawSpin (K mix c projectedPole)
open MellinOddRRAllOddBarnesCrossingKernel (aQ)
open MellinOddRRAllOddReciprocalProjector (B)
open MellinOddRRAllOddAbsoluteNormalization (ddFactor)
open MellinOddRRAllOddLowSpinExact (raw0)
open MellinOddKKAbsoluteLeadingFormula (two_shift)
open MellinOddRROddSevenTreeNormalization (shape)
noncomputable section

def poly (J:ℚ):ℚ:=78*J^6+2340*J^5+33721*J^4+284420*J^3+1454067*J^2+4219670*J+5265214

def combination (J:ℚ):ℚ:=2880*poly J/
  ((J+1)*(J+2)*(J+3)*(J+4)*(J+5)*(J+6)*(J+7)*(J+8)*(J+9))

theorem combine (J:ℕ):
    160475*poch 1 J/poch 9 (J+1)+115120*poch 2 J/poch 8 (J+1)+
      53864*poch 3 J/poch 7 (J+1)+11232*poch 4 J/poch 6 (J+1)=combination J:=by
  rw [show (1:ℚ)=((0:ℕ):ℚ)+1 by norm_num,show (9:ℚ)=((8:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 0 8 J (by decide),
    show (2:ℚ)=((1:ℕ):ℚ)+1 by norm_num,show (8:ℚ)=((7:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 1 7 J (by decide),
    show (3:ℚ)=((2:ℕ):ℚ)+1 by norm_num,show (7:ℚ)=((6:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 2 6 J (by decide),
    show (4:ℚ)=((3:ℕ):ℚ)+1 by norm_num,show (6:ℚ)=((5:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 3 5 J (by decide)]
  unfold combination poly
  norm_num [poch,Nat.factorial]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp (disch:=positivity) <;> ring

theorem dd2:ddFactor 2=16384/25515:=by
  norm_num [ddFactor,MellinOddRRAllOddAbsoluteNormalization.P,poch,Nat.factorial]

theorem K2:K 0=2679075/67108864:=by
  norm_num [K,MellinOddRRAllOddResultRational.commonQ,MellinOddRRAllOddResultRational.half,
    MellinOddRRAllOddBarnesModePolynomial.pref,MellinOddRRAllOddResultRational.b,poch,Nat.factorial]

theorem projected (J:ℕ):rawSpin 2 (2*J)=
    2*(16384/25515:ℚ)*(2679075/67108864)*
      (poch (11/2) (2*J)^2/poch 10 (2*(2*J)))*combination (2*J:ℕ):=by
  have E:=MellinOddRRAllOddHigherRawSpin.exact 0 J
  norm_num only [Nat.zero_add] at E
  rw [E,dd2,K2]
  unfold projectedPole mix c aQ B MellinOddRRAllOddResultRational.b
    MellinOddRRAllOddBarnesModePolynomial.C MellinOddRRAllOddBarnesOuterHigher.T
  norm_num [sum_range_succ,sum_range_zero,poch,Nat.factorial]
  have H:=combine (2*J)
  norm_num [poch] at H
  linear_combination 2*(16384/25515:ℚ)*(2679075/67108864)*(poch (11/2) (2*J)^2/poch 10 (2*(2*J)))*H

def ratio (J:ℚ):ℚ:=5*(2*J+7)*(2*J+9)*poly J/
    (1344*(J+2)*(J+3)*(J+4)^2*(J+6)*(J+7)*(J+8)*(J+9))

theorem coefficient {J:ℚ} (H:0≤J):
    2*(16384/25515:ℚ)*(2679075/67108864)*
      ((((7/2+J)*(9/2+J))/((7/2)*(9/2)))^2)*
      (3024/((2*J+6)*(2*J+7)*(2*J+8)*(2*J+9)))*combination J=
      7560*ratio J/((J+1)*(J+3)*(J+5)):=by
  unfold combination ratio
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  field_simp (disch:=positivity) <;> ring

theorem exact (l:ℕ):rawSpin 2 (2*l)=rawSpin 0 (2*l)*ratio (2*l:ℕ):=by
  rw [projected,raw0]
  let J:=2*l
  have E:poch (11/2) J=poch (7/2) J*((7/2+(J:ℚ))*(9/2+(J:ℚ))/((7/2)*(9/2))):=by
    rw [show (11/2:ℚ)=7/2+2 by norm_num,two_shift (by norm_num:0<(7/2:ℚ))]
    ring
  have D:poch 10 (2*J)=poch 6 (2*J)*(6+(2*J:ℕ))*(7+(2*J:ℕ))*(8+(2*J:ℕ))*(9+(2*J:ℕ))/3024:=by
    rw [show (10:ℚ)=8+2 by norm_num,two_shift (by norm_num:0<(8:ℚ)),
      show (8:ℚ)=6+2 by norm_num,two_shift (by norm_num:0<(6:ℚ))]
    ring
  change 2*(16384/25515:ℚ)*(2679075/67108864)*(poch (11/2) J^2/poch 10 (2*J))*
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
end AdS4CFT3.MellinOddRRAllOddThirdRawRatio
