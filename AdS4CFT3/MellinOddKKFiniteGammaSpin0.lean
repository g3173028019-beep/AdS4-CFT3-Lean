import AdS4CFT3.MellinOddKKFiniteGammaArithmetic
/-! # The exact Gamma determinant on the J=0 physical charge ray
The compactified asymptotic criterion is sharpened to a charge-by-charge
sign test. Upper triangles remain conditional on their primary sources.
The sign proof takes place in a charge-centred Horner chart, not a plot. -/
namespace AdS4CFT3.MellinOddKKFiniteGammaSpin0
open MellinOddKKFiniteGammaArithmetic (rawAt finiteDisc k1 k2 k3 k4 horner horner_positive)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
private def m1 (p:ℚ):ℚ := 2*(p-1)*(p+2)*(3*p+10)/(3*(p+1)*(2*p+7))
private theorem m1_eq {p:ℚ} (hp:1<p) : rawAt p 0 1=m1 p := by
  have z:0<p:=by linarith
  change ((1:ℕ).factorial:ℚ)*(2*(p-1)*(p+2)*(3*p+10)/(3*(p+1)*(2*p+7)))/(1)=_
  norm_num [m1,Nat.factorial] <;> field_simp (disch:=positivity) <;> ring
private def m2 (p:ℚ):ℚ := 4*(p-1)*(p+2)*(3*p+14)*(5*p^2+40*p+72)/(15*(p+3)*(2*p+9)*(2*p+11))
private theorem m2_eq {p:ℚ} (hp:1<p) : rawAt p 0 2=m2 p := by
  have z:0<p:=by linarith
  change ((2:ℕ).factorial:ℚ)*(2*(p-1)*(p+2)*(3*p+14)*(5*p^2+40*p+72)/(15*(p+3)*(2*p+9)*(2*p+11)))/(1)=_
  norm_num [m2,Nat.factorial] <;> field_simp (disch:=positivity) <;> ring
private def m3 (p:ℚ):ℚ := 8*(p-1)*(p+2)*(p+4)*(35*p^4+770*p^3+6132*p^2+20680*p+24352)/(35*(p+5)*(2*p+11)*(2*p+13)*(2*p+15))
private theorem m3_eq {p:ℚ} (hp:1<p) : rawAt p 0 3=m3 p := by
  have z:0<p:=by linarith
  change ((3:ℕ).factorial:ℚ)*(4*(p-1)*(p+2)*(p+4)*(35*p^4+770*p^3+6132*p^2+20680*p+24352)/ (105*(p+5)*(2*p+11)*(2*p+13)*(2*p+15)))/(1)=_
  norm_num [m3,Nat.factorial] <;> field_simp (disch:=positivity) <;> ring
private def m4 (p:ℚ):ℚ := 16*(p-1)*(p+2)*(p+4)*(3*p+22)*(35*p^5+1120*p^4+13804*p^3+81264*p^2+226112*p+234240)/(105*(p+7)*(2*p+13)*(2*p+15)*(2*p+17)*(2*p+19))
private theorem m4_eq {p:ℚ} (hp:1<p) : rawAt p 0 4=m4 p := by
  have z:0<p:=by linarith
  change ((4:ℕ).factorial:ℚ)*(2*(p-1)*(p+2)*(p+4)*(3*p+22)* (35*p^5+1120*p^4+13804*p^3+81264*p^2+226112*p+234240)/ (315*(p+7)*(2*p+13)*(2*p+15)*(2*p+17)*(2*p+19)))/(1)=_
  norm_num [m4,Nat.factorial] <;> field_simp (disch:=positivity) <;> ring
private def c1 (p:ℚ):ℚ := 2*(p-1)*(p+2)*(3*p+10)/(3*(p+1)*(2*p+7))
private theorem c1_eq {p:ℚ} (hp:1<p) : k1 (rawAt p 0)=c1 p := by
  have z:0<p:=by linarith
  simp only [k1,m1_eq hp]
  unfold m1 c1
  field_simp (disch:=positivity) <;> ring
private def c2 (p:ℚ):ℚ := 8*(p-1)*(p+2)*(90*p^6+2051*p^5+19132*p^4+93943*p^3+256952*p^2+371898*p+222588)/(45*(p+1)^2*(p+3)*(2*p+7)^2*(2*p+9)*(2*p+11))
private theorem c2_eq {p:ℚ} (hp:1<p) : k2 (rawAt p 0)=c2 p := by
  have z:0<p:=by linarith
  simp only [k2,c1_eq hp,m1_eq hp,m2_eq hp]
  unfold m1 m2 c1 c2
  field_simp (disch:=positivity) <;> ring
private def c3 (p:ℚ):ℚ := 64*(p-1)*(p+2)*(3780*p^11+167324*p^10+3365873*p^9+40722786*p^8+330246143*p^7+1889541284*p^6+7791021087*p^5+23124403742*p^4+48262582427*p^3+67132961742*p^2+55699809480*p+20764456272)/(945*(p+1)^3*(p+3)*(p+5)*(2*p+7)^3*(2*p+9)*(2*p+11)*(2*p+13)*(2*p+15))
private theorem c3_eq {p:ℚ} (hp:1<p) : k3 (rawAt p 0)=c3 p := by
  have z:0<p:=by linarith
  simp only [k3,c1_eq hp,c2_eq hp,m1_eq hp,m2_eq hp,m3_eq hp]
  unfold m1 m2 m3 c1 c2 c3
  field_simp (disch:=positivity) <;> ring
private def c4 (p:ℚ):ℚ := 256*(p-1)*(p+2)*(453600*p^19+40257232*p^18+1652805568*p^17+41837614680*p^16+734029995214*p^15+9513972918241*p^14+94839591624741*p^13+747633229169883*p^12+4756559389880667*p^11+24789998347281231*p^10+106887582618710069*p^9+382889765970897659*p^8+1136647401205193319*p^7+2767940918798439242*p^6+5426937977354132792*p^5+8325613284644447628*p^4+9580983794440950150*p^3+7742849653115508204*p^2+3902584656501389880*p+919890665152830000)/(4725*(p+1)^4*(p+3)^2*(p+5)*(p+7)*(2*p+7)^4*(2*p+9)^2*(2*p+11)^2*(2*p+13)*(2*p+15)*(2*p+17)*(2*p+19))
private theorem c4_eq {p:ℚ} (hp:1<p) : k4 (rawAt p 0)=c4 p := by
  have z:0<p:=by linarith
  simp only [k4,c1_eq hp,c2_eq hp,c3_eq hp,m1_eq hp,m2_eq hp,m3_eq hp,m4_eq hp]
  unfold m1 m2 m3 m4 c1 c2 c3 c4
  field_simp (disch:=positivity) <;> ring
private def unshiftedRow : List ℤ := [40988354501682,55628500383810,33853906012482,12166939306929,2860071031264,459540477416,51118402838,3887854101,193517854,5693464,75200]
private def unshiftedPref (p:ℚ):ℚ := 128*(p-1)^2*(p+2)^2
private def unshiftedDen (p:ℚ):ℚ := 4725*(p+1)^2*(p+3)^2*(p+5)*(2*p+7)^2*(2*p+9)^2*(2*p+11)^2*(2*p+13)*(2*p+15)
theorem unshifted_formula {p:ℚ} (hp:1<p) : finiteDisc 3 0 p =
    -(unshiftedPref p*horner unshiftedRow (p-3)/unshiftedDen p) := by
  have z:0<p:=by linarith
  change k1 (rawAt p 0)*k3 (rawAt p 0)-2*(k2 (rawAt p 0))^2=_
  rw [c1_eq hp,c2_eq hp,c3_eq hp]
  unfold c1 c2 c3 unshiftedPref unshiftedRow unshiftedDen
  norm_num only [horner,Int.cast_ofNat,Int.cast_natCast]
  field_simp (disch:=positivity) <;> ring
theorem unshifted_tail {p:ℚ} (hp:3≤p) : finiteDisc 3 0 p<0 := by
  rw [unshifted_formula (by linarith)]
  have a:0<horner unshiftedRow (p-3):=horner_positive (sub_nonneg.mpr hp) (by decide) (by decide)
  have z:0<p:=by linarith
  apply neg_lt_zero.mpr
  unfold unshiftedPref unshiftedDen
  positivity [sub_pos.mpr (show 1<p by linarith)]
private def translatedRow : List ℤ := [1883222940709183065071685858000,7710423545861973305588601543600,9076829509736329809772658324700,5753217132927781236220011084090,2387787455168936998494776957160,712583754882181639435605382860,161306128360682271862897051090,28640820297828646531789543863,4077314143927574294796854222,472189030163688357691528865,44896032485430075138888130,3522482763957018304231651,228394323296038546384264,12214552052564820151355,535797583181457837220,19087629005361863804,543710316334328126,12092743605375320,202384677117280,2397670340512,17928351648,63633920]
private def translatedPref (p:ℚ):ℚ := 4096*(p-1)^2*(p+2)^2
private def translatedDen (p:ℚ):ℚ := 165375*(p+1)^3*(p+3)^3*(p+5)^2*(p+7)*(2*p+7)^3*(2*p+9)^3*(2*p+11)^3*(2*p+13)^2*(2*p+15)^2*(2*p+17)*(2*p+19)
theorem translated_formula {p:ℚ} (hp:1<p) : finiteDisc 4 0 p =
    (translatedPref p*horner translatedRow (p-9)/translatedDen p) := by
  have z:0<p:=by linarith
  change 2*k2 (rawAt p 0)*k4 (rawAt p 0)-3*(k3 (rawAt p 0))^2=_
  rw [c2_eq hp,c3_eq hp,c4_eq hp]
  unfold c2 c3 c4 translatedPref translatedRow translatedDen
  norm_num only [horner,Int.cast_ofNat,Int.cast_natCast]
  field_simp (disch:=positivity) <;> ring
theorem translated_tail {p:ℚ} (hp:9≤p) : 0<finiteDisc 4 0 p := by
  rw [translated_formula (by linarith)]
  have a:0<horner translatedRow (p-9):=horner_positive (sub_nonneg.mpr hp) (by decide) (by decide)
  have z:0<p:=by linarith
  unfold translatedPref translatedDen
  positivity [sub_pos.mpr (show 1<p by linarith)]
theorem translated_low {b:ℕ} (h:b<3) : finiteDisc 4 0 (2*(b:ℚ)+3)<0 := by
  interval_cases b <;> decide +kernel
end AdS4CFT3.MellinOddKKFiniteGammaSpin0
