import AdS4CFT3.MellinOddKKFiniteGammaArithmetic
/-! # The exact Gamma determinant on the J=4 physical charge ray
The compactified asymptotic criterion is sharpened to a charge-by-charge
sign test. Upper triangles remain conditional on their primary sources.
The sign proof takes place in a charge-centred Horner chart, not a plot. -/
namespace AdS4CFT3.MellinOddKKFiniteGammaSpin4
open MellinOddKKFiniteGammaArithmetic (rawAt finiteDisc k1 k2 k3 k4 horner horner_positive)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
private def m1 (p:ℚ):ℚ := 2*(p-1)*(p+2)*(p+8)*(11*p+82)/(11*p*(p+9)*(2*p+15))
private theorem m1_eq {p:ℚ} (hp:1<p) : rawAt p 2 1=m1 p := by
  have z:0<p:=by linarith
  change ((1:ℕ).factorial:ℚ)*(256*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(11*p+82)/ (385*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(2*p+15)))/(128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7)))=_
  norm_num [m1,Nat.factorial] <;> field_simp (disch:=positivity) <;> ring
private def m2 (p:ℚ):ℚ := 4*(p-1)*(p+1)*(p+8)*(p+10)*(143*p^3+2990*p^2+19096*p+34096)/(143*p*(p+9)*(p+11)*(2*p+17)*(2*p+19))
private theorem m2_eq {p:ℚ} (hp:1<p) : rawAt p 2 2=m2 p := by
  have z:0<p:=by linarith
  change ((2:ℕ).factorial:ℚ)*(256*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)* (143*p^3+2990*p^2+19096*p+34096)/ (5005*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(2*p+17)*(2*p+19)))/(128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7)))=_
  norm_num [m2,Nat.factorial] <;> field_simp (disch:=positivity) <;> ring
private def m3 (p:ℚ):ℚ := 8*(p-1)*(p+1)*(p+3)*(p+8)*(p+10)*(p+12)*(143*p^4+4914*p^3+60148*p^2+300936*p+478944)/(143*p*(p+9)*(p+11)*(p+13)*(2*p+19)*(2*p+21)*(2*p+23))
private theorem m3_eq {p:ℚ} (hp:1<p) : rawAt p 2 3=m3 p := by
  have z:0<p:=by linarith
  change ((3:ℕ).factorial:ℚ)*(512*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(143*p^4+4914*p^3+60148*p^2+300936*p+478944)/(15015*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(2*p+19)*(2*p+21)*(2*p+23)))/(128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7)))=_
  norm_num [m3,Nat.factorial] <;> field_simp (disch:=positivity) <;> ring
private def m4 (p:ℚ):ℚ := 16*(p-1)*(p+1)*(p+3)*(p+5)*(p+8)*(p+10)*(p+12)*(p+14)*(2431*p^6+135694*p^5+3043068*p^4+34762280*p^3+210525344*p^2+629667456*p+714696192)/(2431*p*(p+6)*(p+9)*(p+11)*(p+13)*(p+15)*(2*p+21)*(2*p+23)*(2*p+25)*(2*p+27))
private theorem m4_eq {p:ℚ} (hp:1<p) : rawAt p 2 4=m4 p := by
  have z:0<p:=by linarith
  change ((4:ℕ).factorial:ℚ)*(256*(p-1)*(p+2)*(p+4)*(p+8)*(p+10)*(p+12)*(p+14)*(2431*p^6+135694*p^5+3043068*p^4+34762280*p^3+210525344*p^2+629667456*p+714696192)/(255255*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(2*p+21)*(2*p+23)*(2*p+25)*(2*p+27)))/(128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7)))=_
  norm_num [m4,Nat.factorial] <;> field_simp (disch:=positivity) <;> ring
private def c1 (p:ℚ):ℚ := 2*(p-1)*(p+2)*(p+8)*(11*p+82)/(11*p*(p+9)*(2*p+15))
private theorem c1_eq {p:ℚ} (hp:1<p) : k1 (rawAt p 2)=c1 p := by
  have z:0<p:=by linarith
  simp only [k1,m1_eq hp]
  unfold m1 c1
  field_simp (disch:=positivity) <;> ring
private def c2 (p:ℚ):ℚ := 8*(p-1)*(p+8)*(3146*p^8+179079*p^7+4250866*p^6+54763871*p^5+416259966*p^4+1897098602*p^3+5043315296*p^2+7311221048*p+4969197376)/(1573*p^2*(p+9)^2*(p+11)*(2*p+15)^2*(2*p+17)*(2*p+19))
private theorem c2_eq {p:ℚ} (hp:1<p) : k2 (rawAt p 2)=c2 p := by
  have z:0<p:=by linarith
  simp only [k2,c1_eq hp,m1_eq hp,m2_eq hp]
  unfold m1 m2 c1 c2
  field_simp (disch:=positivity) <;> ring
private def c3 (p:ℚ):ℚ := 64*(p-1)*(p+8)*(69212*p^14+7364092*p^13+358689423*p^12+10531873988*p^11+206996767165*p^10+2864055047310*p^9+28603706543553*p^8+208307235844348*p^7+1106595190086753*p^6+4265396631371796*p^5+11876807108750460*p^4+24070162398737184*p^3+36159701944654560*p^2+38309805052917632*p+20468243252481024)/(17303*p^3*(p+9)^3*(p+11)*(p+13)*(2*p+15)^3*(2*p+17)*(2*p+19)*(2*p+21)*(2*p+23))
private theorem c3_eq {p:ℚ} (hp:1<p) : k3 (rawAt p 2)=c3 p := by
  have z:0<p:=by linarith
  simp only [k3,c1_eq hp,c2_eq hp,m1_eq hp,m2_eq hp,m3_eq hp]
  unfold m1 m2 m3 c1 c2 c3
  field_simp (disch:=positivity) <;> ring
private def c4 (p:ℚ):ℚ := 768*(p-1)*(p+8)*(1346034976*p^24+270392275248*p^23+25669671407936*p^22+1534070166831976*p^21+64805538411069378*p^20+2058740401242849375*p^19+51059943305932581587*p^18+1012786175790896184409*p^17+16322948458661311344441*p^16+215959028476906070935573*p^15+2359877272923158274256783*p^14+21359036696978110398429305*p^13+160128761275650166431633541*p^12+991976752304641696344748178*p^11+5054522649440163013697683332*p^10+21052044842593632773579608684*p^9+71206156028784538144331222618*p^8+194943099660290788697627909380*p^7+435133540737301677854507826944*p^6+814407926198921560281358870656*p^5+1335277185569514492726319446496*p^4+1930898930832406653562486293696*p^3+2244767661925106228051576467968*p^2+1738403834327763019357097963520*p+640498581818441755344359424000)/(42063593*p^4*(p+6)*(p+9)^4*(p+11)^2*(p+13)*(p+15)*(2*p+15)^4*(2*p+17)^2*(2*p+19)^2*(2*p+21)*(2*p+23)*(2*p+25)*(2*p+27))
private theorem c4_eq {p:ℚ} (hp:1<p) : k4 (rawAt p 2)=c4 p := by
  have z:0<p:=by linarith
  simp only [k4,c1_eq hp,c2_eq hp,c3_eq hp,m1_eq hp,m2_eq hp,m3_eq hp,m4_eq hp]
  unfold m1 m2 m3 m4 c1 c2 c3 c4
  field_simp (disch:=positivity) <;> ring
private def unshiftedRow : List ℤ := [11113349443816469850,11712504089403251530,5640082388586637616,1646832977468565127,325951660306134718,46238902030589383,4835942387825782,376586844593733,21696274915232,901763185659,25631573538,446356968,3591744]
private def unshiftedPref (p:ℚ):ℚ := 128*(p-1)^2*(p+1)*(p+8)^2*(p+10)
private def unshiftedDen (p:ℚ):ℚ := 224939*p^3*(p+9)^3*(p+11)^2*(p+13)*(2*p+15)^2*(2*p+17)^2*(2*p+19)^2*(2*p+21)*(2*p+23)
theorem unshifted_formula {p:ℚ} (hp:1<p) : finiteDisc 3 2 p =
    -(unshiftedPref p*horner unshiftedRow (p-3)/unshiftedDen p) := by
  have z:0<p:=by linarith
  change k1 (rawAt p 2)*k3 (rawAt p 2)-2*(k2 (rawAt p 2))^2=_
  rw [c1_eq hp,c2_eq hp,c3_eq hp]
  unfold c1 c2 c3 unshiftedPref unshiftedRow unshiftedDen
  norm_num only [horner,Int.cast_ofNat,Int.cast_natCast]
  field_simp (disch:=positivity) <;> ring
theorem unshifted_tail {p:ℚ} (hp:3≤p) : finiteDisc 3 2 p<0 := by
  rw [unshifted_formula (by linarith)]
  have a:0<horner unshiftedRow (p-3):=horner_positive (sub_nonneg.mpr hp) (by decide) (by decide)
  have z:0<p:=by linarith
  apply neg_lt_zero.mpr
  unfold unshiftedPref unshiftedDen
  positivity [sub_pos.mpr (show 1<p by linarith)]
private def translatedRow : List ℤ := [7309267843939885160638400166450243260400,14736270828720101570883884155597426297080,13505525576205336883580789512198174891104,7630416190782648815809778769161623700250,3016132541091681167060622855223406513640,893861351458246937253860646040403760460,207370002762978226665551013042445551144,38767951949262233459660574889591266101,5960769178214231286580427120064848056,764891525156100577439284397994419671,82786267601220000143146227477524224,7614137340753615670964206387239456,598045369260388171780240631438262,40224943677204376703803281736106,2318570400643707252371564167216,114379809908044370325805229365,4812755559547782930186928876,171715351367079721820219427,5149574133011432091488760,128174108511450890038268,2600883388908391618078,41930118683527414744,516638300324563552,4569471363750560,25829433302688,70084864512]
private def translatedPref (p:ℚ):ℚ := 12288*(p-1)^2*(p+1)*(p+8)^2*(p+10)
private def translatedDen (p:ℚ):ℚ := 546826709*p^4*(p+6)*(p+9)^4*(p+11)^3*(p+13)^2*(p+15)*(2*p+15)^3*(2*p+17)^3*(2*p+19)^3*(2*p+21)^2*(2*p+23)^2*(2*p+25)*(2*p+27)
theorem translated_formula {p:ℚ} (hp:1<p) : finiteDisc 4 2 p =
    (translatedPref p*horner translatedRow (p-7)/translatedDen p) := by
  have z:0<p:=by linarith
  change 2*k2 (rawAt p 2)*k4 (rawAt p 2)-3*(k3 (rawAt p 2))^2=_
  rw [c2_eq hp,c3_eq hp,c4_eq hp]
  unfold c2 c3 c4 translatedPref translatedRow translatedDen
  norm_num only [horner,Int.cast_ofNat,Int.cast_natCast]
  field_simp (disch:=positivity) <;> ring
theorem translated_tail {p:ℚ} (hp:7≤p) : 0<finiteDisc 4 2 p := by
  rw [translated_formula (by linarith)]
  have a:0<horner translatedRow (p-7):=horner_positive (sub_nonneg.mpr hp) (by decide) (by decide)
  have z:0<p:=by linarith
  unfold translatedPref translatedDen
  positivity [sub_pos.mpr (show 1<p by linarith)]
theorem translated_low {b:ℕ} (h:b<2) : finiteDisc 4 2 (2*(b:ℚ)+3)<0 := by
  interval_cases b <;> decide +kernel
end AdS4CFT3.MellinOddKKFiniteGammaSpin4
