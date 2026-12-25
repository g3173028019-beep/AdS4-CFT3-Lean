import AdS4CFT3.TwistedABJMActualHandleLogFactorStability
import AdS4CFT3.TwistedABJMActualMixedRadialBallBudget
/-! # Explicit physical chiral and Weyl factor errors in a log ball

For unit fugacities, radial exterior pairs automatically have
normalized chiral center divisor clearance proportional to their
letter modulus. Compact links have the explicit d+8h clearance.
Thus every actual normalized chiral relative perturbation is ≤8h/d.

For a same-node candidate with radial spacing s>0 (s≤1), an ordered
non-diagonal ratio has |1−t|≥(s/2)|t|. This follows directly from
exp(s)≥1+s on actual real radial separation, and holds for all angular
locations. Therefore actual vector entry relative change is ≤8h/s,
with diagonal terms exactly one. These concrete bounds permit true
handle log-modulus stability without assuming anything about the
exact corrected vacuum's radial spacing or a uniform near-divisor
gap off the original candidate.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Metric
variable {N:ℕ}{Y:Flavors}

theorem actual_mixed_chiral_center_relative_clearance(U:∀a,‖Y a‖=1)
    (l:CoeffPoint N){h d:ℝ}(h0:0≤h)(d0:0<d)(d38:d≤3/8)
    (P:actualCompactRadialClearance Y l (d+8*h))(i j:Fin N)(a:Fin 4):
    d/2*‖normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a‖≤
      ‖1-normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a‖:=by
  let t:=actualLogChartRatio l (.inl i) (.inr j)
  let x:=normalizedLetter Y t a
  have E:‖x‖=‖t‖:=normalizedLetter_unit_modulus Y t U a
  change d/2*‖x‖≤‖1-x‖
  rw [E]
  by_cases small:‖t‖≤1/2
  · have K:=complex_one_sub_norm_lower_small x
    rw [E] at K
    have H:=mul_le_mul_of_nonneg_right (show d/2≤1 by linarith) (norm_nonneg t)
    linarith
  · by_cases large:2≤‖t‖
    · have K:=complex_one_sub_norm_lower_large x
      rw [E] at K
      have H:=mul_le_mul_of_nonneg_right (show d/2≤1/2 by linarith) (norm_nonneg t)
      linarith
    · have H:d+8*h≤‖1-x‖:=P i j (lt_of_not_ge small) (lt_of_not_ge large) a
      have G:=mul_le_mul_of_nonneg_left (lt_of_not_ge large).le (show 0≤d/2 by positivity)
      linarith

theorem actual_mixed_chiral_factor_relative_errors(U:∀a,‖Y a‖=1)
    (l w:CoeffPoint N){h d:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)
    (W:w∈closedBall l h)(P:actualCompactRadialClearance Y l (d+8*h)):
    actualNormalizedChiralRelativeErrors Y l w (8*h/d):=by
  intro i j a
  let s:=normalizedLetter Y (actualLogChartRatio w (.inl i) (.inr j)) a
  let t:=normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a
  have tp:0<‖t‖:=by
    dsimp [t]
    rw [normalizedLetter_unit_modulus _ _ U a,actualLogChartRatio,Complex.norm_exp]
    exact Real.exp_pos _
  have C:d/2*‖t‖≤‖1-t‖:=actual_mixed_chiral_center_relative_clearance U l h0 d0 d38 P i j a
  have cp:0<d/2*‖t‖:=mul_pos (by positivity) tp
  have E:‖s-t‖≤4*h*‖t‖:=actual_normalized_letters_log_perturbation l w (by linarith) W i j a
  change ‖(1-s)/(1-t)-1‖≤8*h/d
  apply (letter_factor_relative_deviation cp C E).trans
  have tn:‖t‖≠0:=tp.ne'
  have dn:d≠0:=d0.ne'
  field_simp [tn,dn] <;> ring_nf <;> exact le_rfl

theorem complex_radial_gap_relative (u v:ℂ){s:ℝ}(s0:0<s)(s1:s≤1)
    (Sep:s≤|v.re-u.re|):
    s/2*‖Complex.exp (v-u)‖≤‖1-Complex.exp (v-u)‖:=by
  let t:=Complex.exp (v-u)
  let δ:ℝ:=v.re-u.re
  have E:‖t‖=Real.exp δ:=by simp [t,δ,Complex.norm_exp,Complex.sub_re]
  have rp:0<‖t‖:=by rw [E];exact Real.exp_pos _
  change s/2*‖t‖≤‖1-t‖
  by_cases D:0≤δ
  · have X:s≤δ:=by rwa [abs_of_nonneg D] at Sep
    have R:1+s≤‖t‖:=by
      rw [E]
      calc
        1+s=s+1:=by ring
        _≤Real.exp s:=Real.add_one_le_exp s
        _≤Real.exp δ:=Real.exp_le_exp.mpr X
    have H:=complex_one_sub_norm_lower_large t
    have G:s/(1+s)*‖t‖≤‖t‖-1:=by
      rw [div_mul_eq_mul_div,div_le_iff₀ (show 0<1+s by linarith)]
      nlinarith
    have Q:s/2≤s/(1+s):=by
      rw [div_le_div_iff₀ (by norm_num :0<(2:ℝ)) (show 0<1+s by linarith)]
      nlinarith [mul_nonneg s0.le (sub_nonneg.mpr s1)]
    exact (mul_le_mul_of_nonneg_right Q rp.le).trans (G.trans H)
  · have X:δ≤-s:=by rw [abs_of_neg (lt_of_not_ge D)] at Sep;linarith
    have R:‖t‖≤1/(1+s):=by
      rw [E]
      have A:=Real.exp_le_exp.mpr X
      rw [Real.exp_neg] at A
      exact A.trans (by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_left zero_le_one (show 0<1+s by linarith) (by linarith [Real.add_one_le_exp s]))
    have H:=complex_one_sub_norm_lower_small t
    have K:‖t‖*(1+s)≤1:=by
      rwa [le_div_iff₀ (show 0<1+s by linarith)] at R
    have G:s*‖t‖≤1-‖t‖:=by nlinarith
    exact (mul_le_mul_of_nonneg_right (by linarith :s/2≤s) rp.le).trans (G.trans H)

theorem actual_radial_spacing_vector_relative_errors(l w:CoeffPoint N){h s:ℝ}
    (h0:0≤h)(hhalf:h≤1/2)(s0:0<s)(s1:s≤1)(W:w∈closedBall l h)
    (L:∀i j:Fin N,i≠j→s≤|(l (.inl i)).re-(l (.inl j)).re|)
    (U:∀i j:Fin N,i≠j→s≤|(l (.inr i)).re-(l (.inr j)).re|):
    actualVectorRelativeErrors (lowerTuple (actualExpCartanLogPoint l))
      (lowerTuple (actualExpCartanLogPoint w)) (8*h/s) ∧
    actualVectorRelativeErrors (upperTuple (actualExpCartanLogPoint l))
      (upperTuple (actualExpCartanLogPoint w)) (8*h/s):=by
  have Factor(i j:CoeffIndex N)(Sep:s≤|(l j).re-(l i).re|):
      ‖(1-actualLogChartRatio w i j)/(1-actualLogChartRatio l i j)-1‖≤8*h/s:=by
    let t:=actualLogChartRatio l i j
    let t':=actualLogChartRatio w i j
    have tp:0<‖t‖:=norm_pos_iff.mpr (Complex.exp_ne_zero _)
    have G:s/2*‖t‖≤‖1-t‖:=complex_radial_gap_relative (l i) (l j) s0 s1 Sep
    have D:0<s/2*‖t‖:=mul_pos (by positivity) tp
    have E:=actual_log_chart_ratio_perturbation l w hhalf W i j
    change ‖(1-t')/(1-t)-1‖≤8*h/s
    apply (letter_factor_relative_deviation D G E).trans
    have tn:‖t‖≠0:=tp.ne'
    field_simp [tn,s0.ne'] <;> ring_nf <;> exact le_rfl
  constructor
  · intro i j
    by_cases eq:j=i
    · simp [vectorEntry,eq]; positivity
    · simp only [vectorEntry,if_neg eq]
      change ‖(1-actualExpCartanLogPoint w (.inl j)/actualExpCartanLogPoint w (.inl i))/
        (1-actualExpCartanLogPoint l (.inl j)/actualExpCartanLogPoint l (.inl i))-1‖≤_
      rw [←actual_log_chart_ratio_eq,←actual_log_chart_ratio_eq]
      exact Factor (.inl i) (.inl j) (L j i eq)
  · intro i j
    by_cases eq:j=i
    · simp [vectorEntry,eq]; positivity
    · simp only [vectorEntry,if_neg eq]
      change ‖(1-actualExpCartanLogPoint w (.inr j)/actualExpCartanLogPoint w (.inr i))/
        (1-actualExpCartanLogPoint l (.inr j)/actualExpCartanLogPoint l (.inr i))-1‖≤_
      rw [←actual_log_chart_ratio_eq,←actual_log_chart_ratio_eq]
      exact Factor (.inr i) (.inr j) (U j i eq)

#print axioms actual_mixed_chiral_factor_relative_errors
#print axioms actual_radial_spacing_vector_relative_errors
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
