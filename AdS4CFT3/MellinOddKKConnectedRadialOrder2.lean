import AdS4CFT3.MellinOddKKConnectedRadialNormalization
/-! # Compact normalization check of radial order 2
Each equation identifies a rational compact-chart entry with its
explicit old triangular primary expression. The charge chart alone
does not identify its sixth-diagonal candidate with the CFT source. -/
namespace AdS4CFT3.MellinOddKKConnectedRadialOrder2
open MellinOddKKConnectedChargeData (numerator denominator chart)
open MellinMixedKKAngularMomentPrimitive (eval)
open MellinOddKKConnectedRadialNormalization (Match raw)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem spin0 : Match 2 0 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [60,820,3744,5616,-2176,-8064] (p:ℝ)⁻¹ / eval [60,780,3285,4455] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^2 * ((((2:ℕ).factorial:ℚ)*(2*(p-1)*(p+2)*(3*p+14)*(5*p^2+40*p+72)/(15*(p+3)*(2*p+9)*(2*p+11)))/(1) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem spin2 : Match 2 1 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [28,752,7860,39504,91696,54976,-99584,-95232] (p:ℝ)⁻¹ / eval [28,728,7049,30100,47775,0] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^2 * ((((2:ℕ).factorial:ℚ)*(16*(p-1)*(p+2)*(p+4)*(p+6)*(7*p^3+118*p^2+624*p+992)/ (21*(p+3)*(p+5)*(p+7)*(2*p+13)*(2*p+15)))/(8*p*(p+2)/(3*(p+1)*(p+3))) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem spin4 : Match 2 2 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [572,22256,336852,2445840,8228208,8442624,-8565632,-10910720] (p:ℝ)⁻¹ / eval [572,21736,308737,1943084,4572711,0] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^2 * ((((2:ℕ).factorial:ℚ)*(256*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)* (143*p^3+2990*p^2+19096*p+34096)/ (5005*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(2*p+17)*(2*p+19)))/(128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7))) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem spin6 : Match 2 3 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [1020,51952,1021012,9512016,40318640,51915968,-41340672,-61479936] (p:ℝ)⁻¹ / eval [1020,51000,950385,7824420,24017175,0] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^2 * ((((2:ℕ).factorial:ℚ)*(2048*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(255*p^3+6358*p^2+47360*p+91488)/(58905*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(2*p+21)*(2*p+23)))/(1024*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10) / (231*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11))) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem spin8 : Match 2 4 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [532,33488,807068,9115952,45956048,67914752,-46763648,-77064192] (p:ℝ)⁻¹ / eval [532,32984,759563,7699636,28997325,0] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^2 * ((((2:ℕ).factorial:ℚ)*(65536*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(p+18)*(133*p^3+3850*p^2+32696*p+66896)/(855855*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(p+19)*(2*p+25)*(2*p+27)))/(32768*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)/ (6435*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15))) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem whole {l:ℕ} (d:2+l≤6) : Match 2 l := by
  have b:l≤4:=by omega
  interval_cases l <;> first | exact spin0 | exact spin2 | exact spin4 | exact spin6 | exact spin8 | exact spin10
end AdS4CFT3.MellinOddKKConnectedRadialOrder2
