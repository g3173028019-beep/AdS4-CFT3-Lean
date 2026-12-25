import AdS4CFT3.MellinOddRRAllOddFifthRawRatio
/-!
# Original Mellin s=17 (physical odd τ=13) raw RR source at all even spins

The literal u=3 outer mixture contains sixteen modes and seven
coincident reciprocal labels. Their exact integer-projector
contraction is determined from the already established original
Barnes source readout, without using any of the six independent
tree charge channels or their descendant subtraction.
-/
namespace AdS4CFT3.MellinOddRRAllOddSixthRawRatio
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddHigherRawSpin (K mix c projectedPole)
open MellinOddRRAllOddBarnesCrossingKernel (aQ)
open MellinOddRRAllOddReciprocalProjector (B)
open MellinOddRRAllOddAbsoluteNormalization (ddFactor)
open MellinOddRRAllOddLowSpinExact (raw0)
open MellinOddRROddSevenTreeNormalization (shape)
open MellinOddKKPrimaryFourLegFactor (append)
noncomputable section

def combination (J:ℚ):ℚ:=725760*(176*J^12 + 16896*J^11 + 770838*J^10 + 22017760*J^9 + 436905908*J^8 + 6322957568*J^7 + 68240283404*J^6 + 552432226880*J^5 + 3328129371016*J^4 + 14569918279936*J^3 + 44133997668833*J^2 + 83500700409360*J + 75216579628050)/((J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15))

theorem combine (J:ℕ):
    (1606259655/8:ℚ)*poch 1 J/poch 15 (J+1)+
    (598693095/4:ℚ)*poch 2 J/poch 14 (J+1)+
    (102932550:ℚ)*poch 3 J/poch 13 (J+1)+
    (63291900:ℚ)*poch 4 J/poch 12 (J+1)+
    (32758800:ℚ)*poch 5 J/poch 11 (J+1)+
    (12450720:ℚ)*poch 6 J/poch 10 (J+1)+
    (2280960:ℚ)*poch 7 J/poch 9 (J+1)=combination J:=by
  rw [show (1:ℚ)=((0:ℕ):ℚ)+1 by norm_num,show (15:ℚ)=((14:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 0 14 J (by decide)]
  rw [show (2:ℚ)=((1:ℕ):ℚ)+1 by norm_num,show (14:ℚ)=((13:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 1 13 J (by decide)]
  rw [show (3:ℚ)=((2:ℕ):ℚ)+1 by norm_num,show (13:ℚ)=((12:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 2 12 J (by decide)]
  rw [show (4:ℚ)=((3:ℕ):ℚ)+1 by norm_num,show (12:ℚ)=((11:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 3 11 J (by decide)]
  rw [show (5:ℚ)=((4:ℕ):ℚ)+1 by norm_num,show (11:ℚ)=((10:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 4 10 J (by decide)]
  rw [show (6:ℚ)=((5:ℕ):ℚ)+1 by norm_num,show (10:ℚ)=((9:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 5 9 J (by decide)]
  rw [show (7:ℚ)=((6:ℕ):ℚ)+1 by norm_num,show (9:ℚ)=((8:ℕ):ℚ)+1 by norm_num,
    mul_div_assoc,MellinOddRRAllOddIntegerPoleRatio.ratio 6 8 J (by decide)]
  unfold combination
  norm_num [poch,Nat.factorial]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp (disch:=positivity) <;> ring

theorem dd5:ddFactor 5=65536/5746615875:=by
  norm_num [ddFactor,MellinOddRRAllOddAbsoluteNormalization.P,poch,Nat.factorial]
theorem K5:K 3=821766070125/1099511627776:=by
  norm_num [K,MellinOddRRAllOddResultRational.commonQ,MellinOddRRAllOddResultRational.half,
    MellinOddRRAllOddBarnesModePolynomial.pref,MellinOddRRAllOddResultRational.b,poch,Nat.factorial]

theorem projected (J:ℕ):rawSpin 5 (2*J)=
    2*(65536/5746615875:ℚ)*(821766070125/1099511627776:ℚ)*
      (poch (17/2) (2*J)^2/poch 16 (2*(2*J)))*combination (2*J:ℕ):=by
  have E:=MellinOddRRAllOddHigherRawSpin.exact 3 J
  rw [E,dd5,K5]
  unfold projectedPole mix c aQ B MellinOddRRAllOddResultRational.b
    MellinOddRRAllOddBarnesModePolynomial.C MellinOddRRAllOddBarnesOuterHigher.T
  norm_num [sum_range_succ,sum_range_zero,poch,Nat.factorial,Nat.choose]
  have H:=combine (2*J)
  norm_num [poch] at H
  linear_combination 2*(65536/5746615875:ℚ)*(821766070125/1099511627776:ℚ)*(poch (17/2) (2*J)^2/poch 16 (2*(2*J)))*H

theorem shift {a:ℚ} (ha:0<a) (s J:ℕ):
    poch (a+s) J=poch a J*poch (a+J) s/poch a s:=by
  have E:poch a s*poch (a+s) J=poch a J*poch (a+J) s:=by rw [←append,←append,Nat.add_comm s J]
  apply (eq_div_iff (MellinOddKKPrimaryAngularNormalization.positive ha _).ne').2
  linear_combination E

def ratio (J:ℚ):ℚ:=(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(176*J^12 + 16896*J^11 + 770838*J^10 + 22017760*J^9 + 436905908*J^8 + 6322957568*J^7 + 68240283404*J^6 + 552432226880*J^5 + 3328129371016*J^4 + 14569918279936*J^3 + 44133997668833*J^2 + 83500700409360*J + 75216579628050)/(32768*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15))

theorem coefficient {J:ℚ} (H:0≤J):
    2*(65536/5746615875:ℚ)*(821766070125/1099511627776:ℚ)*((((7/2+J)*(9/2+J)*(11/2+J)*(13/2+J)*(15/2+J))/(135135/32:ℚ))^2)*
      (10897286400/((6+2*J)*(7+2*J)*(8+2*J)*(9+2*J)*(10+2*J)*(11+2*J)*(12+2*J)*(13+2*J)*(14+2*J)*(15+2*J)))*combination J=
      7560*ratio J/((J+1)*(J+3)*(J+5)):=by
  unfold combination ratio
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  field_simp (disch:=positivity) <;> ring

#print axioms projected
#print axioms coefficient
end
end AdS4CFT3.MellinOddRRAllOddSixthRawRatio
