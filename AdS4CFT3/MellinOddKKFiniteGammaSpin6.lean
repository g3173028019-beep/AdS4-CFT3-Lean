import AdS4CFT3.MellinOddKKFiniteGammaArithmetic
/-! # The exact Gamma determinant on the J=6 physical charge ray
The compactified asymptotic criterion is sharpened to a charge-by-charge
sign test. Upper triangles remain conditional on their primary sources.
The sign proof takes place in a charge-centred Horner chart, not a plot. -/
namespace AdS4CFT3.MellinOddKKFiniteGammaSpin6
open MellinOddKKFiniteGammaArithmetic (rawAt finiteDisc k1 k2 k3 k4 horner horner_positive)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
private def m1 (p:ℚ):ℚ := 2*(p-1)*(p+2)*(p+12)*(15*p+142)/(15*p*(p+13)*(2*p+19))
private theorem m1_eq {p:ℚ} (hp:1<p) : rawAt p 3 1=m1 p := by
  have z:0<p:=by linarith
  change ((1:ℕ).factorial:ℚ)*(2048*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(15*p+142)/ (3465*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(2*p+19)))/(1024*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10) / (231*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)))=_
  norm_num [m1,Nat.factorial] <;> field_simp (disch:=positivity) <;> ring
private def m2 (p:ℚ):ℚ := 4*(p-1)*(p+1)*(p+12)*(p+14)*(255*p^3+6358*p^2+47360*p+91488)/(255*p*(p+13)*(p+15)*(2*p+21)*(2*p+23))
private theorem m2_eq {p:ℚ} (hp:1<p) : rawAt p 3 2=m2 p := by
  have z:0<p:=by linarith
  change ((2:ℕ).factorial:ℚ)*(2048*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(255*p^3+6358*p^2+47360*p+91488)/(58905*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(2*p+21)*(2*p+23)))/(1024*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10) / (231*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)))=_
  norm_num [m2,Nat.factorial] <;> field_simp (disch:=positivity) <;> ring
private def m3 (p:ℚ):ℚ := 8*(p-1)*(p+1)*(p+3)*(p+12)*(p+14)*(p+16)*(1615*p^4+65246*p^3+932140*p^2+5350792*p+9243232)/(1615*p*(p+13)*(p+15)*(p+17)*(2*p+23)*(2*p+25)*(2*p+27))
private theorem m3_eq {p:ℚ} (hp:1<p) : rawAt p 3 3=m3 p := by
  have z:0<p:=by linarith
  change ((3:ℕ).factorial:ℚ)*(4096*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(1615*p^4+65246*p^3+932140*p^2+5350792*p+9243232)/(1119195*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(2*p+23)*(2*p+25)*(2*p+27)))/(1024*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10) / (231*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)))=_
  norm_num [m3,Nat.factorial] <;> field_simp (disch:=positivity) <;> ring
private def c1 (p:ℚ):ℚ := 2*(p-1)*(p+2)*(p+12)*(15*p+142)/(15*p*(p+13)*(2*p+19))
private theorem c1_eq {p:ℚ} (hp:1<p) : k1 (rawAt p 3)=c1 p := by
  have z:0<p:=by linarith
  simp only [k1,m1_eq hp]
  unfold m1 c1
  field_simp (disch:=positivity) <;> ring
private def c2 (p:ℚ):ℚ := 8*(p-1)*(p+12)*(7650*p^8+557999*p^7+16901018*p^6+276265887*p^5+2639409682*p^4+14858124274*p^3+47197309824*p^2+77474594376*p+59603977440)/(3825*p^2*(p+13)^2*(p+15)*(2*p+19)^2*(2*p+21)*(2*p+23))
private theorem c2_eq {p:ℚ} (hp:1<p) : k2 (rawAt p 3)=c2 p := by
  have z:0<p:=by linarith
  simp only [k2,c1_eq hp,m1_eq hp,m2_eq hp]
  unfold m1 m2 c1 c2
  field_simp (disch:=positivity) <;> ring
private def c3 (p:ℚ):ℚ := 64*(p-1)*(p+12)*(4360500*p^14+594862196*p^13+37048272813*p^12+1387130740096*p^11+34668781983875*p^10+608106358999434*p^9+7668272742549079*p^8+70087630006798760*p^7+462697357927165107*p^6+2179313961281321320*p^5+7211521551807031248*p^4+16734240180358077024*p^3+28256991154556160528*p^2+34984186741997291520*p+22143747837030624000)/(1090125*p^3*(p+13)^3*(p+15)*(p+17)*(2*p+19)^3*(2*p+21)*(2*p+23)*(2*p+25)*(2*p+27))
private theorem c3_eq {p:ℚ} (hp:1<p) : k3 (rawAt p 3)=c3 p := by
  have z:0<p:=by linarith
  simp only [k3,c1_eq hp,c2_eq hp,m1_eq hp,m2_eq hp,m3_eq hp]
  unfold m1 m2 m3 c1 c2 c3
  field_simp (disch:=positivity) <;> ring
private def unshiftedRow : List ℤ := [7027751043843734531250,6340404198315580796250,2591237128256350752600,637376609675488126545,105632355281012232510,12494672196384157457,1087681896446559362,70577025159730827,3401663746669112,119030758649153,2870344198398,42739578488,296127488]
private def unshiftedPref (p:ℚ):ℚ := 128*(p-1)^2*(p+1)*(p+12)^2*(p+14)
private def unshiftedDen (p:ℚ):ℚ := 18532125*p^3*(p+13)^3*(p+15)^2*(p+17)*(2*p+19)^2*(2*p+21)^2*(2*p+23)^2*(2*p+25)*(2*p+27)
theorem unshifted_formula {p:ℚ} (hp:1<p) : finiteDisc 3 3 p =
    -(unshiftedPref p*horner unshiftedRow (p-3)/unshiftedDen p) := by
  have z:0<p:=by linarith
  change k1 (rawAt p 3)*k3 (rawAt p 3)-2*(k2 (rawAt p 3))^2=_
  rw [c1_eq hp,c2_eq hp,c3_eq hp]
  unfold c1 c2 c3 unshiftedPref unshiftedRow unshiftedDen
  norm_num only [horner,Int.cast_ofNat,Int.cast_natCast]
  field_simp (disch:=positivity) <;> ring
theorem unshifted_tail {p:ℚ} (hp:3≤p) : finiteDisc 3 3 p<0 := by
  rw [unshifted_formula (by linarith)]
  have a:0<horner unshiftedRow (p-3):=horner_positive (sub_nonneg.mpr hp) (by decide) (by decide)
  have z:0<p:=by linarith
  apply neg_lt_zero.mpr
  unfold unshiftedPref unshiftedDen
  positivity [sub_pos.mpr (show 1<p by linarith)]
end AdS4CFT3.MellinOddKKFiniteGammaSpin6
