import AdS4CFT3.MellinOddKKConnectedRadialNormalization
/-! # Compact normalization check of radial order 6
Each equation identifies a rational compact-chart entry with its
explicit old triangular primary expression. The charge chart alone
does not identify its sixth-diagonal candidate with the CFT source. -/
namespace AdS4CFT3.MellinOddKKConnectedRadialOrder6
open MellinOddKKConnectedChargeData (numerator denominator chart)
open MellinMixedKKAngularMomentPrimitive (eval)
open MellinOddKKConnectedRadialNormalization (Match raw)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem spin0 : Match 6 0 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [64064,5829824,237293056,5698437888,89636738048,968902564864,7334904086528,38806268760064,139872405880832,321389064192000,388544079855616,22375233486848,-506559666847744,-412826770341888] (p:ℝ)⁻¹ / eval [64064,4932928,162226064,2953590640,32151395276,209242165132,753793411371,1159525191825] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^6 * ((((6:ℕ).factorial:ℚ)*(4*(p-1)*(p+2)*(p+4)*(p+6)*(1001*p^9+80080*p^8+2794792*p^7+55728816*p^6+697851440*p^5+5672079296*p^4+29794992768*p^3+96980068864*p^2+176094367744*p+134383714304)/(45045*(p+11)*(2*p+17)*(2*p+19)*(2*p+21)*(2*p+23)*(2*p+25)*(2*p+27)))/(1) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem whole {l:ℕ} (d:6+l≤6) : Match 6 l := by
  have b:l≤0:=by omega
  interval_cases l <;> first | exact spin0 | exact spin2 | exact spin4 | exact spin6 | exact spin8 | exact spin10
end AdS4CFT3.MellinOddKKConnectedRadialOrder6
