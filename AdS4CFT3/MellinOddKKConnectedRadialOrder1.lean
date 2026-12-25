import AdS4CFT3.MellinOddKKConnectedRadialNormalization
/-! # Compact normalization check of radial order 1
Each equation identifies a rational compact-chart entry with its
explicit old triangular primary expression. The charge chart alone
does not identify its sixth-diagonal candidate with the CFT source. -/
namespace AdS4CFT3.MellinOddKKConnectedRadialOrder1
open MellinOddKKConnectedChargeData (numerator denominator chart)
open MellinMixedKKAngularMomentPrimitive (eval)
open MellinOddKKConnectedRadialNormalization (Match raw)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem spin0 : Match 1 0 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [6,26,8,-40] (p:ℝ)⁻¹ / eval [6,27,21] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^1 * ((((1:ℕ).factorial:ℚ)*(2*(p-1)*(p+2)*(3*p+10)/(3*(p+1)*(2*p+7)))/(1) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem spin2 : Match 1 1 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [14,146,408,40,-608] (p:ℝ)⁻¹ / eval [14,147,385,0] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^1 * ((((1:ℕ).factorial:ℚ)*(16*(p-1)*(p+2)^2*(p+4)*(7*p+38)/(21*(p+1)*(p+3)*(p+5)*(2*p+11)))/(8*p*(p+2)/(3*(p+1)*(p+3))) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem spin4 : Match 1 2 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [22,362,1608,632,-2624] (p:ℝ)⁻¹ / eval [22,363,1485,0] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^1 * ((((1:ℕ).factorial:ℚ)*(256*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(11*p+82)/ (385*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(2*p+15)))/(128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7))) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem spin6 : Match 1 3 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [30,674,3992,2120,-6816] (p:ℝ)⁻¹ / eval [30,675,3705,0] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^1 * ((((1:ℕ).factorial:ℚ)*(2048*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(15*p+142)/ (3465*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(2*p+19)))/(1024*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10) / (231*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11))) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem spin8 : Match 1 4 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [38,1082,7944,4888,-13952] (p:ℝ)⁻¹ / eval [38,1083,7429,0] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^1 * ((((1:ℕ).factorial:ℚ)*(65536*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(19*p+218)/(122265*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(2*p+23)))/(32768*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)/ (6435*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15))) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem spin10 : Match 1 5 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [46,1586,13848,9320,-24800] (p:ℝ)⁻¹ / eval [46,1587,13041,0] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^1 * ((((1:ℕ).factorial:ℚ)*(524288*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(p+18)*(p+20)*(23*p+310)/(1062347*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(p+19)*(p+21)*(2*p+27)))/(262144*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(p+18)/(46189*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(p+19))) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem whole {l:ℕ} (d:1+l≤6) : Match 1 l := by
  have b:l≤5:=by omega
  interval_cases l <;> first | exact spin0 | exact spin2 | exact spin4 | exact spin6 | exact spin8 | exact spin10
end AdS4CFT3.MellinOddKKConnectedRadialOrder1
