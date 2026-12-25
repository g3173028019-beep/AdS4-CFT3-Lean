import AdS4CFT3.M2AllRankGroupedThermalCycles
/-! # Uniform fixed-grade bounds from the actual source moment recursion
At fixed real Cartan data the nonnegative Wick coefficient of the
true extremal stress determinant is controlled by (1+S₁)^m. The
exponent in the bound is its number of traces, not the O(N²) number
of matrix entries. This permits rapid concentration on a changing
rank space to be used after coefficient extraction. -/
noncomputable section
open scoped Classical PowerSeries
namespace AdS4CFT3.M2AllRankOrdered
open Finset Oscillatory PowerSeries
variable {N:ℕ}

theorem grade_bound_by_observed_power (x:Vec N)(m:ℕ):
    coeff m (extremalSeries x)≤(1+thermalCycle x 1)^m:=by
  have pos:0≤thermalCycle x 1:=(power_trace_le_first x 0).1
  let B:=1+thermalCycle x 1
  have hB:1≤B:=by dsimp [B];linarith
  induction m using Nat.strong_induction_on with
  | ind m ih=>
    cases m with
    | zero=>simp only [pow_zero,coeff_zero_eq_constantCoeff_apply,vacuum_normalized_series,le_refl]
    | succ n=>
      have term(j:ℕ):thermalCycle x (j+1)*coeff (n-j) (extremalSeries x)≤B^(n+1):=by
        have h1:=mul_le_mul (power_trace_le_first x j).2 (ih (n-j) (by omega))
          (nonnegative_whole_grouped_source x (n-j)) pos
        have h2:thermalCycle x 1≤B:=by dsimp [B];linarith
        change _≤B^(n+1)
        rw [pow_succ']
        exact h1.trans (mul_le_mul h2 (pow_le_pow_right₀ hB (Nat.sub_le ..)) (pow_nonneg (by linarith:B≥0) _) (by linarith))
      have e:=literal_thermal_cycle_recursion x n
      have H:=sum_le_sum (s:=range (n+1)) (fun (j:ℕ) _=>term j)
      rw [←e,sum_const,card_range,nsmul_eq_mul] at H
      have hn:0<(n:ℝ)+1:=by positivity
      have hb:0≤B^(n+1):=pow_nonneg (by linarith:B≥0) _
      have ub:0≤coeff (n+1) (extremalSeries x):=nonnegative_whole_grouped_source x _
      rw [Nat.cast_add_one] at H
      apply le_of_not_gt
      intro bad
      have gap:=mul_lt_mul_of_pos_left bad hn
      have enlarge:=mul_nonneg hn.le ub
      linarith only [H,gap,enlarge]

theorem source_trace_is_at_most_rank_squared (x:Vec N):thermalCycle x 1≤(N:ℝ)^2:=by
  have b(p:Block N):thermalSquare x p≤1:=pow_le_one₀ (M2FIRankTwo.sech_pos _).le (M2FIRankTwo.sech_at_most_one _)
  unfold thermalCycle
  calc (∑p:Block N,(thermalSquare x p)^1)≤∑_p:Block N,(1:ℝ):=sum_le_sum (fun p _=>by simpa using b p)
       _=(N:ℝ)^2:=by simp [Block,pow_two]

theorem unnormalized_extremal_poly_bound (x:Vec N)(m:ℕ):0≤extremalMoment x m ∧
    extremalMoment x m≤(m.factorial:ℝ)^2*(1+(N:ℝ)^2)^m:=by
  exact ⟨mul_nonneg (sq_nonneg _) (nonnegative_whole_grouped_source x m),
    mul_le_mul_of_nonneg_left ((grade_bound_by_observed_power x m).trans
      (pow_le_pow_left₀ (by linarith [(power_trace_le_first x 0).1]) (by gcongr;exact source_trace_is_at_most_rank_squared x) m)) (sq_nonneg _)⟩

theorem extremal_rank_envelope (n m:ℕ)(hn:0<n)(a:ℝ)(ha:1≤a)(x:Vec n):
    |extremalMoment x m/a^m|≤((m.factorial:ℝ)^2*2^m)*(n:ℝ)^(2*m):=by
  obtain ⟨lo,upp⟩:=unnormalized_extremal_poly_bound x m
  have hr:1≤(n:ℝ):=by exact_mod_cast hn
  have hr2:1≤(n:ℝ)^2:=one_le_pow₀ hr
  have h:1+(n:ℝ)^2≤2*(n:ℝ)^2:=by linarith
  rw [abs_of_nonneg (div_nonneg lo (pow_nonneg (by linarith:a≥0) m))]
  calc extremalMoment x m/a^m≤extremalMoment x m:=div_le_self lo (one_le_pow₀ ha)
       _≤(m.factorial:ℝ)^2*(2*(n:ℝ)^2)^m:=upp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (sq_nonneg _))
       _=_:=by rw [mul_pow,←pow_mul];ring

#print axioms grade_bound_by_observed_power
#print axioms extremal_rank_envelope
end AdS4CFT3.M2AllRankOrdered
