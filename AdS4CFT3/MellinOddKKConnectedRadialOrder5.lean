import AdS4CFT3.MellinOddKKConnectedRadialNormalization
/-! # Compact normalization check of radial order 5
Each equation identifies a rational compact-chart entry with its
explicit old triangular primary expression. The charge chart alone
does not identify its sixth-diagonal candidate with the CFT source. -/
namespace AdS4CFT3.MellinOddKKConnectedRadialOrder5
open MellinOddKKConnectedChargeData (numerator denominator chart)
open MellinMixedKKAngularMomentPrimitive (eval)
open MellinOddKKConnectedRadialNormalization (Match raw)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem spin0 : Match 5 0 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [7392,485408,13926528,228939392,2374321664,16087305728,70974117888,194342598656,282880000000,74996678656,-329669148672,-312229232640] (p:ℝ)⁻¹ / eval [7392,417648,9794400,122032680,851978358,3160148607,4865140665] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^5 * ((((5:ℕ).factorial:ℚ)*(4*(p-1)*(p+2)*(p+4)*(p+6)*(3*p+26)*(77*p^6+3542*p^5+65604*p^4+621896*p^3+3152864*p^2+8004352*p+7818240)/(3465*(p+9)*(2*p+15)*(2*p+17)*(2*p+19)*(2*p+21)*(2*p+23)))/(1) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem spin2 : Match 5 1 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [32032,3207776,144478048,3863470624,68182421376,834673102208,7246709771264,44778912159232,194145542100992,567822035634176,1019274452901888,810488274386944,-484909301760000,-1423927761960960,-735825729945600] (p:ℝ)⁻¹ / eval [32032,2898896,114482368,2576758184,36152974858,323771196749,1807361973417,5749580007171,7980261614325,0] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^5 * ((((5:ℕ).factorial:ℚ)*(32*(p-1)*(p+2)*(p+4)*(p+6)*(p+10)*(p+12)*(1001*p^7+65208*p^6+1773200*p^5+25953200*p^4+219223984*p^3+1058146752*p^2+2666222080*p+2661406720)/(45045*(p+9)*(p+11)*(p+13)*(2*p+19)*(2*p+21)*(2*p+23)*(2*p+25)*(2*p+27)))/(8*p*(p+2)/(3*(p+1)*(p+3))) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem whole {l:ℕ} (d:5+l≤6) : Match 5 l := by
  have b:l≤1:=by omega
  interval_cases l <;> first | exact spin0 | exact spin2 | exact spin4 | exact spin6 | exact spin8 | exact spin10
end AdS4CFT3.MellinOddKKConnectedRadialOrder5
