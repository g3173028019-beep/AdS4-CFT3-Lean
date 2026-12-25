import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryData
/-!
# Exact rational components of the actual charge 3, inward 6 residue

Every term retains its original bare pole or physical ancestor
and the true short radial and spin shift factors. Rational
components are calculated once for the exact denominator clearing.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKSixthRadialChargeThreePrimaryData
noncomputable section

def rad0Num (J:ℚ):ℚ:=4*J + 14
def rad0Den (J:ℚ):ℚ:=7*J/2 + 14
theorem rad0Eq (J:ℚ):shiftA (7/2) J=rad0Num J/rad0Den J:=by
  unfold shiftA rad0Num rad0Den
  all_goals (congr 1 <;> ring)

def spin0Num (J:ℚ):ℚ:=(J + 7/2)*(J + 9/2)
def spin0Den (J:ℚ):ℚ:=(J + 5)*(16*J + 64)
theorem spin0Eq (J:ℚ):shiftJ (7/2) (J+0)=spin0Num J/spin0Den J:=by
  unfold shiftJ spin0Num spin0Den
  all_goals (congr 1 <;> ring)

def rad1Num (J:ℚ):ℚ:=5*J + 45/2
def rad1Den (J:ℚ):ℚ:=9*J/2 + 45/2
theorem rad1Eq (J:ℚ):shiftA (9/2) J=rad1Num J/rad1Den J:=by
  unfold shiftA rad1Num rad1Den
  all_goals (congr 1 <;> ring)

def spin1Num (J:ℚ):ℚ:=(J + 11/2)*(J + 13/2)
def spin1Den (J:ℚ):ℚ:=(J + 7)*(16*J + 96)
theorem spin1Eq (J:ℚ):shiftJ (7/2) (J+2)=spin1Num J/spin1Den J:=by
  unfold shiftJ spin1Num spin1Den
  all_goals (congr 1 <;> ring)

def rad2Num (J:ℚ):ℚ:=6*J + 33
def rad2Den (J:ℚ):ℚ:=11*J/2 + 33
theorem rad2Eq (J:ℚ):shiftA (11/2) J=rad2Num J/rad2Den J:=by
  unfold shiftA rad2Num rad2Den
  all_goals (congr 1 <;> ring)

def spin2Num (J:ℚ):ℚ:=(J + 15/2)*(J + 17/2)
def spin2Den (J:ℚ):ℚ:=(J + 9)*(16*J + 128)
theorem spin2Eq (J:ℚ):shiftJ (7/2) (J+4)=spin2Num J/spin2Den J:=by
  unfold shiftJ spin2Num spin2Den
  all_goals (congr 1 <;> ring)

def rad3Num (J:ℚ):ℚ:=7*J + 91/2
def rad3Den (J:ℚ):ℚ:=13*J/2 + 91/2
theorem rad3Eq (J:ℚ):shiftA (13/2) J=rad3Num J/rad3Den J:=by
  unfold shiftA rad3Num rad3Den
  all_goals (congr 1 <;> ring)

def spin3Num (J:ℚ):ℚ:=(J + 19/2)*(J + 21/2)
def spin3Den (J:ℚ):ℚ:=(J + 11)*(16*J + 160)
theorem spin3Eq (J:ℚ):shiftJ (7/2) (J+6)=spin3Num J/spin3Den J:=by
  unfold shiftJ spin3Num spin3Den
  all_goals (congr 1 <;> ring)

def rad4Num (J:ℚ):ℚ:=8*J + 60
def rad4Den (J:ℚ):ℚ:=15*J/2 + 60
theorem rad4Eq (J:ℚ):shiftA (15/2) J=rad4Num J/rad4Den J:=by
  unfold shiftA rad4Num rad4Den
  all_goals (congr 1 <;> ring)

def spin4Num (J:ℚ):ℚ:=(J + 23/2)*(J + 25/2)
def spin4Den (J:ℚ):ℚ:=(J + 13)*(16*J + 192)
theorem spin4Eq (J:ℚ):shiftJ (7/2) (J+8)=spin4Num J/spin4Den J:=by
  unfold shiftJ spin4Num spin4Den
  all_goals (congr 1 <;> ring)

def rad5Num (J:ℚ):ℚ:=9*J + 153/2
def rad5Den (J:ℚ):ℚ:=17*J/2 + 153/2
theorem rad5Eq (J:ℚ):shiftA (17/2) J=rad5Num J/rad5Den J:=by
  unfold shiftA rad5Num rad5Den
  all_goals (congr 1 <;> ring)

def spin5Num (J:ℚ):ℚ:=(J + 27/2)*(J + 29/2)
def spin5Den (J:ℚ):ℚ:=(J + 15)*(16*J + 224)
theorem spin5Eq (J:ℚ):shiftJ (7/2) (J+10)=spin5Num J/spin5Den J:=by
  unfold shiftJ spin5Num spin5Den
  all_goals (congr 1 <;> ring)

def RNum (J:ℚ):ℚ:=rad0Num J*rad1Num J*rad2Num J*rad3Num J*rad4Num J*rad5Num J
def RDen (J:ℚ):ℚ:=rad0Den J*rad1Den J*rad2Den J*rad3Den J*rad4Den J*rad5Den J

theorem R_exact (J:ℚ):radialProduct (7/2) J 6=RNum J/RDen J:=by
  unfold radialProduct RNum RDen
  norm_num only [prod_range_succ,prod_range_zero,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    show (7/2:ℚ)+0=7/2 by norm_num,show (7/2:ℚ)+1=9/2 by norm_num,show (7/2:ℚ)+2=11/2 by norm_num,show (7/2:ℚ)+3=13/2 by norm_num,show (7/2:ℚ)+4=15/2 by norm_num,show (7/2:ℚ)+5=17/2 by norm_num]
  rw [rad0Eq,rad1Eq,rad2Eq,rad3Eq,rad4Eq,rad5Eq]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
def S0Num (J:ℚ):ℚ:=1
def S0Den (J:ℚ):ℚ:=1

theorem S0_exact (J:ℚ):spinProduct (7/2) J 0=S0Num J/S0Den J:=by
  unfold spinProduct S0Num S0Den
  norm_num only [prod_range_succ,prod_range_zero,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    show (2:ℚ)*0=0 by norm_num,show (2:ℚ)*1=2 by norm_num,show (2:ℚ)*2=4 by norm_num,show (2:ℚ)*3=6 by norm_num,show (2:ℚ)*4=8 by norm_num,show (2:ℚ)*5=10 by norm_num]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev]; ring)
def S1Num (J:ℚ):ℚ:=spin0Num J
def S1Den (J:ℚ):ℚ:=spin0Den J

theorem S1_exact (J:ℚ):spinProduct (7/2) J 1=S1Num J/S1Den J:=by
  unfold spinProduct S1Num S1Den
  norm_num only [prod_range_succ,prod_range_zero,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    show (2:ℚ)*0=0 by norm_num,show (2:ℚ)*1=2 by norm_num,show (2:ℚ)*2=4 by norm_num,show (2:ℚ)*3=6 by norm_num,show (2:ℚ)*4=8 by norm_num,show (2:ℚ)*5=10 by norm_num]
  rw [spin0Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev]; ring)
def S2Num (J:ℚ):ℚ:=spin0Num J*spin1Num J
def S2Den (J:ℚ):ℚ:=spin0Den J*spin1Den J

theorem S2_exact (J:ℚ):spinProduct (7/2) J 2=S2Num J/S2Den J:=by
  unfold spinProduct S2Num S2Den
  norm_num only [prod_range_succ,prod_range_zero,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    show (2:ℚ)*0=0 by norm_num,show (2:ℚ)*1=2 by norm_num,show (2:ℚ)*2=4 by norm_num,show (2:ℚ)*3=6 by norm_num,show (2:ℚ)*4=8 by norm_num,show (2:ℚ)*5=10 by norm_num]
  rw [spin0Eq,spin1Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev]; ring)
def S3Num (J:ℚ):ℚ:=spin0Num J*spin1Num J*spin2Num J
def S3Den (J:ℚ):ℚ:=spin0Den J*spin1Den J*spin2Den J

theorem S3_exact (J:ℚ):spinProduct (7/2) J 3=S3Num J/S3Den J:=by
  unfold spinProduct S3Num S3Den
  norm_num only [prod_range_succ,prod_range_zero,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    show (2:ℚ)*0=0 by norm_num,show (2:ℚ)*1=2 by norm_num,show (2:ℚ)*2=4 by norm_num,show (2:ℚ)*3=6 by norm_num,show (2:ℚ)*4=8 by norm_num,show (2:ℚ)*5=10 by norm_num]
  rw [spin0Eq,spin1Eq,spin2Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev]; ring)
def S4Num (J:ℚ):ℚ:=spin0Num J*spin1Num J*spin2Num J*spin3Num J
def S4Den (J:ℚ):ℚ:=spin0Den J*spin1Den J*spin2Den J*spin3Den J

theorem S4_exact (J:ℚ):spinProduct (7/2) J 4=S4Num J/S4Den J:=by
  unfold spinProduct S4Num S4Den
  norm_num only [prod_range_succ,prod_range_zero,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    show (2:ℚ)*0=0 by norm_num,show (2:ℚ)*1=2 by norm_num,show (2:ℚ)*2=4 by norm_num,show (2:ℚ)*3=6 by norm_num,show (2:ℚ)*4=8 by norm_num,show (2:ℚ)*5=10 by norm_num]
  rw [spin0Eq,spin1Eq,spin2Eq,spin3Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev]; ring)
def S5Num (J:ℚ):ℚ:=spin0Num J*spin1Num J*spin2Num J*spin3Num J*spin4Num J
def S5Den (J:ℚ):ℚ:=spin0Den J*spin1Den J*spin2Den J*spin3Den J*spin4Den J

theorem S5_exact (J:ℚ):spinProduct (7/2) J 5=S5Num J/S5Den J:=by
  unfold spinProduct S5Num S5Den
  norm_num only [prod_range_succ,prod_range_zero,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    show (2:ℚ)*0=0 by norm_num,show (2:ℚ)*1=2 by norm_num,show (2:ℚ)*2=4 by norm_num,show (2:ℚ)*3=6 by norm_num,show (2:ℚ)*4=8 by norm_num,show (2:ℚ)*5=10 by norm_num]
  rw [spin0Eq,spin1Eq,spin2Eq,spin3Eq,spin4Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev]; ring)
def S6Num (J:ℚ):ℚ:=spin0Num J*spin1Num J*spin2Num J*spin3Num J*spin4Num J*spin5Num J
def S6Den (J:ℚ):ℚ:=spin0Den J*spin1Den J*spin2Den J*spin3Den J*spin4Den J*spin5Den J

theorem S6_exact (J:ℚ):spinProduct (7/2) J 6=S6Num J/S6Den J:=by
  unfold spinProduct S6Num S6Den
  norm_num only [prod_range_succ,prod_range_zero,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    show (2:ℚ)*0=0 by norm_num,show (2:ℚ)*1=2 by norm_num,show (2:ℚ)*2=4 by norm_num,show (2:ℚ)*3=6 by norm_num,show (2:ℚ)*4=8 by norm_num,show (2:ℚ)*5=10 by norm_num]
  rw [spin0Eq,spin1Eq,spin2Eq,spin3Eq,spin4Eq,spin5Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev]; ring)


#print axioms R_exact
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryParts
