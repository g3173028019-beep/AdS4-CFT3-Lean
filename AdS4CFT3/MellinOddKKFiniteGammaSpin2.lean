import AdS4CFT3.MellinOddKKFiniteGammaArithmetic
/-! # The exact Gamma determinant on the J=2 physical charge ray
The compactified asymptotic criterion is sharpened to a charge-by-charge
sign test. Upper triangles remain conditional on their primary sources.
The sign proof takes place in a charge-centred Horner chart, not a plot. -/
namespace AdS4CFT3.MellinOddKKFiniteGammaSpin2
open MellinOddKKFiniteGammaArithmetic (rawAt finiteDisc k1 k2 k3 k4 horner horner_positive)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
private def m1 (p:ℚ):ℚ := 2*(p-1)*(p+2)*(p+4)*(7*p+38)/(7*p*(p+5)*(2*p+11))
private theorem m1_eq {p:ℚ} (hp:1<p) : rawAt p 1 1=m1 p := by
  have z:0<p:=by linarith
  change ((1:ℕ).factorial:ℚ)*(16*(p-1)*(p+2)^2*(p+4)*(7*p+38)/(21*(p+1)*(p+3)*(p+5)*(2*p+11)))/(8*p*(p+2)/(3*(p+1)*(p+3)))=_
  norm_num [m1,Nat.factorial] <;> field_simp (disch:=positivity) <;> ring
private def m2 (p:ℚ):ℚ := 4*(p-1)*(p+1)*(p+4)*(p+6)*(7*p^3+118*p^2+624*p+992)/(7*p*(p+5)*(p+7)*(2*p+13)*(2*p+15))
private theorem m2_eq {p:ℚ} (hp:1<p) : rawAt p 1 2=m2 p := by
  have z:0<p:=by linarith
  change ((2:ℕ).factorial:ℚ)*(16*(p-1)*(p+2)*(p+4)*(p+6)*(7*p^3+118*p^2+624*p+992)/ (21*(p+3)*(p+5)*(p+7)*(2*p+13)*(2*p+15)))/(8*p*(p+2)/(3*(p+1)*(p+3)))=_
  norm_num [m2,Nat.factorial] <;> field_simp (disch:=positivity) <;> ring
private def m3 (p:ℚ):ℚ := 8*(p-1)*(p+1)*(p+3)*(p+4)*(p+6)*(p+8)*(77*p^4+2178*p^3+22132*p^2+93688*p+132960)/(77*p*(p+5)*(p+7)*(p+9)*(2*p+15)*(2*p+17)*(2*p+19))
private theorem m3_eq {p:ℚ} (hp:1<p) : rawAt p 1 3=m3 p := by
  have z:0<p:=by linarith
  change ((3:ℕ).factorial:ℚ)*(32*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(77*p^4+2178*p^3+22132*p^2+93688*p+132960)/ (693*(p+5)*(p+7)*(p+9)*(2*p+15)*(2*p+17)*(2*p+19)))/(8*p*(p+2)/(3*(p+1)*(p+3)))=_
  norm_num [m3,Nat.factorial] <;> field_simp (disch:=positivity) <;> ring
private def m4 (p:ℚ):ℚ := 16*(p-1)*(p+1)*(p+3)*(p+4)*(p+8)*(p+10)*(1001*p^6+47762*p^5+921492*p^4+9142328*p^3+48763040*p^2+131019520*p+136522752)/(1001*p*(p+7)*(p+9)*(p+11)*(2*p+17)*(2*p+19)*(2*p+21)*(2*p+23))
private theorem m4_eq {p:ℚ} (hp:1<p) : rawAt p 1 4=m4 p := by
  have z:0<p:=by linarith
  change ((4:ℕ).factorial:ℚ)*(16*(p-1)*(p+2)*(p+4)*(p+8)*(p+10)*(1001*p^6+47762*p^5+921492*p^4+9142328*p^3+48763040*p^2+131019520*p+136522752)/(9009*(p+7)*(p+9)*(p+11)*(2*p+17)*(2*p+19)*(2*p+21)*(2*p+23)))/(8*p*(p+2)/(3*(p+1)*(p+3)))=_
  norm_num [m4,Nat.factorial] <;> field_simp (disch:=positivity) <;> ring
private def c1 (p:ℚ):ℚ := 2*(p-1)*(p+2)*(p+4)*(7*p+38)/(7*p*(p+5)*(2*p+11))
private theorem c1_eq {p:ℚ} (hp:1<p) : k1 (rawAt p 1)=c1 p := by
  have z:0<p:=by linarith
  simp only [k1,m1_eq hp]
  unfold m1 c1
  field_simp (disch:=positivity) <;> ring
private def c2 (p:ℚ):ℚ := 8*(p-1)*(p+4)*(98*p^8+4007*p^7+68698*p^6+643351*p^5+3590666*p^4+12231554*p^3+25060528*p^2+29135944*p+15768480)/(49*p^2*(p+5)^2*(p+7)*(2*p+11)^2*(2*p+13)*(2*p+15))
private theorem c2_eq {p:ℚ} (hp:1<p) : k2 (rawAt p 1)=c2 p := by
  have z:0<p:=by linarith
  simp only [k2,c1_eq hp,m1_eq hp,m2_eq hp]
  unfold m1 m2 c1 c2
  field_simp (disch:=positivity) <;> ring
private def c3 (p:ℚ):ℚ := 64*(p-1)*(p+4)*(15092*p^14+1152436*p^13+40396621*p^12+856677032*p^11+12210721979*p^10+123115814922*p^9+901592751047*p^8+4857494075168*p^7+19348446574883*p^6+57041878373152*p^5+124632284306464*p^4+202282445031744*p^3+240733433627984*p^2+192802742854656*p+76642760113920)/(3773*p^3*(p+5)^3*(p+7)*(p+9)*(2*p+11)^3*(2*p+13)*(2*p+15)*(2*p+17)*(2*p+19))
private theorem c3_eq {p:ℚ} (hp:1<p) : k3 (rawAt p 1)=c3 p := by
  have z:0<p:=by linarith
  simp only [k3,c1_eq hp,c2_eq hp,m1_eq hp,m2_eq hp,m3_eq hp]
  unfold m1 m2 m3 c1 c2 c3
  field_simp (disch:=positivity) <;> ring
private def c4 (p:ℚ):ℚ := 768*(p-1)*(p+4)*(10986976*p^23+1569392336*p^22+105362882016*p^21+4430139927992*p^20+131040270839678*p^19+2901575482825441*p^18+49937272845360839*p^17+684297286141303637*p^16+7584477109883646833*p^15+68679961001611197481*p^14+511126136454946906759*p^13+3134945573476284306633*p^12+15852992529491029976377*p^11+66014395385732472603100*p^10+225957499154826745855012*p^9+635330772465517676734452*p^8+1472339175915066029640774*p^7+2841665251259604755613536*p^6+4643419330656540585402944*p^5+6478803135054415521612256*p^4+7515024959167210669765152*p^3+6673033788741197021079936*p^2+3901897066622727009277440*p+1098324177873014482790400)/(343343*p^4*(p+5)^4*(p+7)^2*(p+9)*(p+11)*(2*p+11)^4*(2*p+13)^2*(2*p+15)^2*(2*p+17)*(2*p+19)*(2*p+21)*(2*p+23))
private theorem c4_eq {p:ℚ} (hp:1<p) : k4 (rawAt p 1)=c4 p := by
  have z:0<p:=by linarith
  simp only [k4,c1_eq hp,c2_eq hp,c3_eq hp,m1_eq hp,m2_eq hp,m3_eq hp,m4_eq hp]
  unfold m1 m2 m3 m4 c1 c2 c3 c4
  field_simp (disch:=positivity) <;> ring
private def unshiftedRow : List ℤ := [14418826251464250,18911788103322450,11414606977437800,4198031579863545,1048845932503494,187642379374945,24649871104802,2394731296403,170614923256,8683978697,299342718,6266104,60160]
private def unshiftedPref (p:ℚ):ℚ := 128*(p-1)^2*(p+1)*(p+4)^2*(p+6)
private def unshiftedDen (p:ℚ):ℚ := 3773*p^3*(p+5)^3*(p+7)^2*(p+9)*(2*p+11)^2*(2*p+13)^2*(2*p+15)^2*(2*p+17)*(2*p+19)
theorem unshifted_formula {p:ℚ} (hp:1<p) : finiteDisc 3 1 p =
    -(unshiftedPref p*horner unshiftedRow (p-3)/unshiftedDen p) := by
  have z:0<p:=by linarith
  change k1 (rawAt p 1)*k3 (rawAt p 1)-2*(k2 (rawAt p 1))^2=_
  rw [c1_eq hp,c2_eq hp,c3_eq hp]
  unfold c1 c2 c3 unshiftedPref unshiftedRow unshiftedDen
  norm_num only [horner,Int.cast_ofNat,Int.cast_natCast]
  field_simp (disch:=positivity) <;> ring
theorem unshifted_tail {p:ℚ} (hp:3≤p) : finiteDisc 3 1 p<0 := by
  rw [unshifted_formula (by linarith)]
  have a:0<horner unshiftedRow (p-3):=horner_positive (sub_nonneg.mpr hp) (by decide) (by decide)
  have z:0<p:=by linarith
  apply neg_lt_zero.mpr
  unfold unshiftedPref unshiftedDen
  positivity [sub_pos.mpr (show 1<p by linarith)]
private def translatedRow : List ℤ := [495049539934321058447189431296588000,1453407755244474691597025128632569640,1765244042756349323693815010456049168,1269997049944107490693430485354078854,626222507218957013898607649993632344,228741521333145168315419039691477508,64898643610784040070913755654251952,14756041718565870010570828252609629,2747383011471993911782471956436228,425318225043545931574875154935867,55342900721240835264399567936696,6098629670835289736890333981896,571937345681240209862908445406,45767809764613519731373896826,3127020739715013769158316168,182161815997271642877771117,9016230500287250094444888,376952646425272847096775,13196005604977759498704,381998962195923770344,8983492491181692478,167293856101370232,2373825748035552,24112278095840,156145056416,484329472]
private def translatedPref (p:ℚ):ℚ := 12288*(p-1)^2*(p+1)*(p+4)^2
private def translatedDen (p:ℚ):ℚ := 3776773*p^4*(p+5)^4*(p+7)^3*(p+9)^2*(p+11)*(2*p+11)^3*(2*p+13)^3*(2*p+15)^3*(2*p+17)^2*(2*p+19)^2*(2*p+21)*(2*p+23)
theorem translated_formula {p:ℚ} (hp:1<p) : finiteDisc 4 1 p =
    (translatedPref p*horner translatedRow (p-7)/translatedDen p) := by
  have z:0<p:=by linarith
  change 2*k2 (rawAt p 1)*k4 (rawAt p 1)-3*(k3 (rawAt p 1))^2=_
  rw [c2_eq hp,c3_eq hp,c4_eq hp]
  unfold c2 c3 c4 translatedPref translatedRow translatedDen
  norm_num only [horner,Int.cast_ofNat,Int.cast_natCast]
  field_simp (disch:=positivity) <;> ring
theorem translated_tail {p:ℚ} (hp:7≤p) : 0<finiteDisc 4 1 p := by
  rw [translated_formula (by linarith)]
  have a:0<horner translatedRow (p-7):=horner_positive (sub_nonneg.mpr hp) (by decide) (by decide)
  have z:0<p:=by linarith
  unfold translatedPref translatedDen
  positivity [sub_pos.mpr (show 1<p by linarith)]
theorem translated_low {b:ℕ} (h:b<2) : finiteDisc 4 1 (2*(b:ℚ)+3)<0 := by
  interval_cases b <;> decide +kernel
end AdS4CFT3.MellinOddKKFiniteGammaSpin2
