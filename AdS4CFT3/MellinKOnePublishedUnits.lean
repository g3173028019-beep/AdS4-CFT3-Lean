import AdS4CFT3.MellinKOneOddMixedSpectrum
/-!
# Published unorbifolded mixed OPE coefficients in unstripped units

The absolute π and radii powers distinguish the two terms of each
coefficient. The anomalous-dimension regular term is printed with a
cube root of six rather than the common normalization at k=1.
-/
namespace AdS4CFT3.MellinKOnePublishedUnits
open Real
open MellinKOneOddMixedSpectrum (unitOne assembled plusOdd semishortOdd gammaOdd)
noncomputable section

theorem pi_split : π^(14/3:ℝ)=π^(8/3:ℝ)*π^2:=by
  rw [show (14/3:ℝ)=8/3+2 by norm_num,Real.rpow_add pi_pos]
  norm_num

theorem cube_join:3*((2:ℝ)^(1/3:ℝ)/(3:ℝ)^(2/3:ℝ))=(6:ℝ)^(1/3:ℝ):=by
  have pos:0<(3:ℝ)^(2/3:ℝ):=by positivity
  have three:(3:ℝ)^(1/3:ℝ)*(3:ℝ)^(2/3:ℝ)=3:=by
    rw [←Real.rpow_add (by norm_num),show (1/3:ℝ)+2/3=1 by norm_num,Real.rpow_one]
  rw [show (6:ℝ)=2*3 by norm_num,Real.mul_rpow (by norm_num) (by norm_num)]
  calc _=((2:ℝ)^(1/3:ℝ)/3^(2/3:ℝ))*(3^(1/3:ℝ)*3^(2/3:ℝ)):=by rw [three];ring
       _=_:=by field_simp [pos.ne'] <;> ring

def protectedLine (num den coef div:ℝ):ℝ:=
  num*2^(1/3:ℝ)/(den*3^(2/3:ℝ)*π^(14/3:ℝ))+
  coef*2^(1/3:ℝ)/(div*3^(2/3:ℝ)*π^(8/3:ℝ))

theorem ordinary {a b c d:ℝ} (hb:b≠0) (hd:d≠0):
    unitOne*((a/b)/π^2+c/d)=protectedLine a b c d:=by
  unfold protectedLine unitOne
  rw [pi_split]
  field_simp [hb,hd,pi_ne_zero,show (3:ℝ)^(2/3:ℝ)≠0 by positivity,
    show π^(8/3:ℝ)≠0 by positivity] <;> ring

theorem protected_spins :
    assembled (22291954008064/4357815) (1561306511441920/6298655363) (plusOdd 4)=
      protectedLine 44583908016128 4357815 12490452091535360 6298655363 ∧
    assembled (254814018760343552/3277699425) (281474976710656/72177105) (semishortOdd 5)=
      protectedLine 509628037520687104 3277699425 2251799813685248 72177105 :=by
  rw [MellinKOneOddMixedSpectrum.reported.1,MellinKOneOddMixedSpectrum.reported.2.1]
  constructor <;> apply ordinary <;> norm_num

theorem anomalous : assembled (-512640462848/693) (-110655386419200/2956811) (gammaOdd 6)=
    -(1025280925696*2^(1/3:ℝ))/(693*3^(2/3:ℝ)*π^(14/3:ℝ))-
    (295081030451200*6^(1/3:ℝ))/(2956811*π^(8/3:ℝ)):=by
  rw [MellinKOneOddMixedSpectrum.reported.2.2,←cube_join,pi_split]
  unfold unitOne
  field_simp [pi_ne_zero,show (3:ℝ)^(2/3:ℝ)≠0 by positivity,
    show π^(8/3:ℝ)≠0 by positivity] <;> ring
#print axioms anomalous
end
end AdS4CFT3.MellinKOnePublishedUnits
