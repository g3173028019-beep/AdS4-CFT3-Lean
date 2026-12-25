import AdS4CFT3.MellinOddKKLargeChargeChart
/-!
# Exact finite-charge normalization and the observable large-charge slope

The reciprocal-charge chart is not fitted from asymptotic samples:
its values equal the explicit finite-p primary expressions, including
the spin-dependent Barnes normalization. Evaluating along physical
charges p=2b+3 then gives both the unit leading limit and the first
relative finite-charge correction, with radial and spin labels fixed.
-/
namespace AdS4CFT3.MellinOddKKLargeChargeObservables
open Real Filter
open scoped Topology
open MellinOddKKLargeChargeChart (weight B profile row lin polynomial)
open MellinOddKKFourthTriangle (table spin8 spin6 spin4 spin2 scalar)
open MellinOddKKTriangularReplay (proposed)
open MellinOddKKChargeValuation (oddCharge)
noncomputable section
set_option maxHeartbeats 3000000

theorem chart_value {q l:ℕ} (range:q+l≤4) {p:ℚ} (hp:1<p):
    (table p q l:ℝ)=weight q l*(p:ℝ)^q*profile (row q l) (1/(p:ℝ)) := by
  have pos:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  rcases q with _|_|_|_|_|q <;> rcases l with _|_|_|_|_|l
  all_goals try omega
  all_goals norm_num [table,proposed,spin8,spin6,spin4,spin2,scalar,MellinOddKKThirdEdgeShape.thirdPrimary,
    weight,row,profile,lin,polynomial,List.range_succ,Nat.choose,Nat.factorial]
  all_goals field_simp (disch:=positivity)
  all_goals ring

def charge (b:ℕ):ℝ:=(oddCharge b:ℝ)
def normalized (q l b:ℕ):ℝ:=(table (oddCharge b) q l:ℝ)/(weight q l*(charge b)^q)

theorem charge_positive (b:ℕ):0<charge b:=by unfold charge oddCharge;push_cast;positivity
theorem physical_chart {q l:ℕ} (range:q+l≤4) (b:ℕ):
    normalized q l b=profile (row q l) (charge b)⁻¹ := by
  unfold normalized
  rw [chart_value range (show 1<oddCharge b by unfold oddCharge;linarith [(Nat.cast_nonneg b:0≤(b:ℚ))])]
  change weight q l*(charge b)^q*profile (row q l) (1/charge b)/(weight q l*(charge b)^q)=_
  rw [one_div]
  field_simp [(MellinOddKKLargeChargeChart.weight_pos q l).ne',(charge_positive b).ne']

theorem unbounded:Tendsto charge atTop atTop := by
  have T:=tendsto_natCast_atTop_atTop (R:=ℝ)
  have eq:charge=(fun b:ℕ=>2*(b:ℝ)+3):=by funext b;unfold charge oddCharge;push_cast;rfl
  rw [eq];exact (T.const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_add (tendsto_const_nhds : Tendsto (fun _ :ℕ=>(3:ℝ)) atTop _)

theorem inverse_charge:Tendsto (fun b=>(charge b)⁻¹) atTop (𝓝[≠] 0):=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp unbounded,
    Filter.Eventually.of_forall (fun b=>by simp [(charge_positive b).ne'])⟩

theorem leading {q l:ℕ} (range:q+l≤4):Tendsto (normalized q l) atTop (𝓝 1) := by
  change Tendsto (fun b=>normalized q l b) atTop (𝓝 1)
  have c:=(MellinOddKKLargeChargeChart.first_order range).continuousAt.tendsto
  have h:=c.comp (inverse_charge.mono_right nhdsWithin_le_nhds)
  simpa only [physical_chart range,Function.comp_def,MellinOddKKLargeChargeChart.value_zero] using h

theorem subleading {q l:ℕ} (range:q+l≤4):
    Tendsto (fun b=>charge b*(normalized q l b-1)) atTop (𝓝 (B q l)) := by
  have d:=(MellinOddKKLargeChargeChart.first_order range).tendsto_slope_zero.comp inverse_charge
  simpa only [Function.comp_def,inv_inv,smul_eq_mul,zero_add,
    MellinOddKKLargeChargeChart.value_zero,physical_chart range] using d

#print axioms chart_value
#print axioms subleading
end
end AdS4CFT3.MellinOddKKLargeChargeObservables
