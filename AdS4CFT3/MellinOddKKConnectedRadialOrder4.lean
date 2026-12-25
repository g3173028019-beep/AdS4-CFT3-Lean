import AdS4CFT3.MellinOddKKConnectedRadialNormalization
/-! # Compact normalization check of radial order 4
Each equation identifies a rational compact-chart entry with its
explicit old triangular primary expression. The charge chart alone
does not identify its sixth-diagonal candidate with the CFT source. -/
namespace AdS4CFT3.MellinOddKKConnectedRadialOrder4
open MellinOddKKConnectedChargeData (numerator denominator chart)
open MellinMixedKKAngularMomentPrimitive (eval)
open MellinOddKKConnectedRadialNormalization (Match raw)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem spin0 : Match 4 0 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [1680,74480,1390592,14162560,84841728,297191168,545466368,278265856,-561774592,-659619840] (p:ℝ)⁻¹ / eval [1680,65520,1017240,7859880,30227505,46293975] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^4 * ((((4:ℕ).factorial:ℚ)*(2*(p-1)*(p+2)*(p+4)*(3*p+22)* (35*p^5+1120*p^4+13804*p^3+81264*p^2+226112*p+234240)/ (315*(p+7)*(2*p+13)*(2*p+15)*(2*p+17)*(2*p+19)))/(1) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem spin2 : Match 4 1 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [16016,1164592,37324144,692731728,8222352128,64970941056,344083224832,1191808411904,2499587096576,2450053066752,-754940542976,-3707526316032,-2096989470720] (p:ℝ)⁻¹ / eval [16016,1073072,30694664,485853368,4595359769,25968065123,81164834751,108222351237,0] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^4 * ((((4:ℕ).factorial:ℚ)*(16*(p-1)*(p+2)*(p+4)*(p+8)*(p+10)*(1001*p^6+47762*p^5+921492*p^4+9142328*p^3+48763040*p^2+131019520*p+136522752)/(9009*(p+7)*(p+9)*(p+11)*(2*p+17)*(2*p+19)*(2*p+21)*(2*p+23)))/(8*p*(p+2)/(3*(p+1)*(p+3))) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem spin4 : Match 4 2 := by
  intro p hp
  have z:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  change eval [38896,4193696,203671968,5882133824,112296227824,1489549014048,14035484879744,94279613062912,445201632071424,1422797915746816,2817689158873088,2617462782296064,-971714738847744,-4136035746447360,-2305324036915200] (p:ℝ)⁻¹ / eval [38896,3967392,178746568,4666936560,77782764631,857718192474,6253500194370,29044677843324,77899012583535,91803009548250,0] (p:ℝ)⁻¹ =
    ((p:ℝ)⁻¹)^4 * ((((4:ℕ).factorial:ℚ)*(256*(p-1)*(p+2)*(p+4)*(p+8)*(p+10)*(p+12)*(p+14)*(2431*p^6+135694*p^5+3043068*p^4+34762280*p^3+210525344*p^2+629667456*p+714696192)/(255255*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(2*p+21)*(2*p+23)*(2*p+25)*(2*p+27)))/(128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7))) : ℚ) : ℝ)
  norm_num [eval,Nat.factorial]
  push_cast
  field_simp (disch:=positivity)
  ring
theorem whole {l:ℕ} (d:4+l≤6) : Match 4 l := by
  have b:l≤2:=by omega
  interval_cases l <;> first | exact spin0 | exact spin2 | exact spin4 | exact spin6 | exact spin8 | exact spin10
end AdS4CFT3.MellinOddKKConnectedRadialOrder4
