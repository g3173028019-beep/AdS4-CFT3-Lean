import AdS4CFT3.MellinOddKKConnectedRadialNormalization
/-! # Compact normalization check of radial order 3
Each equation identifies a rational compact-chart entry with its
explicit old triangular primary expression. The charge chart alone
does not identify its sixth-diagonal candidate with the CFT source. -/
namespace AdS4CFT3.MellinOddKKConnectedRadialOrder3
open MellinOddKKConnectedChargeData (numerator denominator chart)
open MellinMixedKKAngularMomentPrimitive (eval)
open MellinOddKKConnectedRadialNormalization (Match raw)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem spin0 : Match 3 0 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [280,7560,80416,420800,1070848,912512,-933888,-1558528] (p:ℝ)⁻¹ / eval [280,6860,62510,251125,375375] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^3 * ((((3:ℕ).factorial:ℚ)*(4*(p-1)*(p+2)*(p+4)*(35*p^4+770*p^3+6132*p^2+20680*p+24352)/ (105*(p+5)*(2*p+11)*(2*p+13)*(2*p+15)))/(1) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem spin2 : Match 3 1 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [616,30360,639672,7500776,53274336,232500224,593881088,727777664,-35116032,-967809024,-612679680] (p:ℝ)⁻¹ / eval [616,28644,550858,5604291,31787371,95212425,117515475,0] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^3 * ((((3:ℕ).factorial:ℚ)*(32*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(77*p^4+2178*p^3+22132*p^2+93688*p+132960)/ (693*(p+5)*(p+7)*(p+9)*(2*p+15)*(2*p+17)*(2*p+19)))/(8*p*(p+2)/(3*(p+1)*(p+3))) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem spin4 : Match 3 2 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [1144,77064,2218920,35498040,342738912,2022603072,6968867840,11956095360,3721042944,-14014273536,-11034869760] (p:ℝ)⁻¹ / eval [1144,73788,1977118,28170285,225111601,956619807,1688944257,0] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^3 * ((((3:ℕ).factorial:ℚ)*(512*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(143*p^4+4914*p^3+60148*p^2+300936*p+478944)/(15015*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(2*p+19)*(2*p+21)*(2*p+23)))/(128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7))) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem spin6 : Match 3 3 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [12920,1103368,40105960,805235448,9676392096,70232486016,292979394304,602471069312,293603477504,-673509894144,-596299382784] (p:ℝ)⁻¹ / eval [12920,1065900,36515150,664952025,6789471305,36857538075,83116580625,0] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^3 * ((((3:ℕ).factorial:ℚ)*(4096*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(1615*p^4+65246*p^3+932140*p^2+5350792*p+9243232)/(1119195*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(2*p+23)*(2*p+25)*(2*p+27)))/(1024*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10) / (231*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11))) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem whole {l:ℕ} (d:3+l≤6) : Match 3 l := by
  have b:l≤3:=by omega
  interval_cases l <;> first | exact spin0 | exact spin2 | exact spin4 | exact spin6 | exact spin8 | exact spin10
end AdS4CFT3.MellinOddKKConnectedRadialOrder3
