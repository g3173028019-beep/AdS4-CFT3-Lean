import AdS4CFT3.TwistedABJMCyclicActualTransverseEdges
import AdS4CFT3.TwistedABJMActualLogChartRegularMargin
import AdS4CFT3.TwistedABJMActualLogDerivativeNormBudget
/-! # Actual four chiral divisors determine a quantitative slope budget

The microscopic edge slope is precisely the oriented sum of normalized
one-letter slopes s(z)=z/(1−z). Their exact difference is
(z−w)/((1−z)(1−w)), even across radial regimes, provided both
denominators are nonzero. A log ball with radius r≤1/2 changes each
normalized actual letter by at most 4r times its center modulus.
A center bound L and positive divisor clearance d throughout that ball
therefore give uniform microscopic slope magnitude ≤4(1+4r)L/d and
slope fluctuation ≤16rL/d². These are raw finite-rank estimates, not
the sharp large-N estimates on singular/coalescing sequences.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Metric Complex Finset
variable {N:ℕ}{Y:Flavors}

theorem chiral_slope_exact_difference {u v:ℂ}(U:1-u≠0)(V:1-v≠0):
    chiralSlope u-chiralSlope v=(u-v)/((1-u)*(1-v)):=by
  unfold chiralSlope
  field_simp [U,V] <;> ring

theorem chiral_slope_separated_difference_bound {u v:ℂ}{d e:ℝ}
    (d0:0<d)(U:d≤‖1-u‖)(V:d≤‖1-v‖)(E:‖u-v‖≤e):
    ‖chiralSlope u-chiralSlope v‖≤e/d^2:=by
  have un:1-u≠0:=norm_pos_iff.mp (lt_of_lt_of_le d0 U)
  have vn:1-v≠0:=norm_pos_iff.mp (lt_of_lt_of_le d0 V)
  rw [chiral_slope_exact_difference un vn,norm_div,norm_mul]
  have pos:0<‖1-u‖*‖1-v‖:=mul_pos (lt_of_lt_of_le d0 U) (lt_of_lt_of_le d0 V)
  have DD:d^2≤‖1-u‖*‖1-v‖:=by
    rw [pow_two];exact mul_le_mul U V d0.le (norm_nonneg _)
  exact (div_le_div_of_nonneg_right E pos.le).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans E) (pow_pos d0 _) DD)

theorem chiral_slope_separated_magnitude_bound {u:ℂ}{d L:ℝ}
    (d0:0<d)(U:d≤‖1-u‖)(H:‖u‖≤L):
    ‖chiralSlope u‖≤L/d:=by
  rw [chiralSlope,norm_div]
  exact (div_le_div_of_nonneg_right H (lt_of_lt_of_le d0 U).le).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans H) d0 U)

theorem actual_normalized_letters_log_perturbation(l w:CoeffPoint N){r:ℝ}
    (rhalf:r≤1/2)(W:w∈closedBall l r)(i j:Fin N)(a:Fin 4):
    ‖normalizedLetter Y (actualLogChartRatio w (.inl i) (.inr j)) a-
      normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a‖≤
      4*r*‖normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a‖:=by
  let s:=actualLogChartRatio w (.inl i) (.inr j)
  let t:=actualLogChartRatio l (.inl i) (.inr j)
  have E:‖s-t‖≤4*r*‖t‖:=actual_log_chart_ratio_perturbation l w rhalf W (.inl i) (.inr j)
  change ‖normalizedLetter Y s a-normalizedLetter Y t a‖≤4*r*‖normalizedLetter Y t a‖
  have A(c:ℂ):‖c*s-c*t‖≤4*r*‖c*t‖:=by
    rw [←mul_sub,norm_mul,norm_mul]
    exact (mul_le_mul_of_nonneg_left E (norm_nonneg _)).trans_eq (by ring)
  fin_cases a
  · change ‖s/Y 0-t/Y 0‖≤4*r*‖t/Y 0‖
    simpa only [div_eq_mul_inv,mul_comm s,mul_comm t] using A (Y 0)⁻¹
  · change ‖s/Y 1-t/Y 1‖≤4*r*‖t/Y 1‖
    simpa only [div_eq_mul_inv,mul_comm s,mul_comm t] using A (Y 1)⁻¹
  · exact A (Y 2)
  · exact A (Y 3)

theorem four_slope_uniform_bound (u:Fin 4→ℂ){m:ℝ}(H:∀a,‖u a‖≤m):
    ‖orientationDifference u‖≤4*m:=by
  unfold orientationDifference
  have E:=norm_sub_le (u 0+u 1-u 2) (u 3)
  have F:=norm_sub_le (u 0+u 1) (u 2)
  have G:=norm_add_le (u 0) (u 1)
  linarith [H 0,H 1,H 2,H 3]

theorem four_slope_difference_uniform_bound (u v:Fin 4→ℂ){m:ℝ}
    (H:∀a,‖u a-v a‖≤m):
    ‖orientationDifference u-orientationDifference v‖≤4*m:=by
  have E:orientationDifference u-orientationDifference v=orientationDifference (fun a=>u a-v a):=by
    unfold orientationDifference;ring
  rw [E]
  exact four_slope_uniform_bound _ H

theorem actual_chiral_slope_log_ball_budgets(ny:∀a,Y a≠0)
    (l w:CoeffPoint N){r:ℝ}(rhalf:r≤1/2)(W:w∈closedBall l r)
    (R:actualLogChartRegular Y l)(R':actualLogChartRegular Y w)
    {L d:ℝ}(L0:0≤L)(d0:0<d)
    (M:∀i j:Fin N,∀a,‖normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a‖≤L)
    (clear:∀i j:Fin N,∀a,d≤‖1-normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a‖ ∧
      d≤‖1-normalizedLetter Y (actualLogChartRatio w (.inl i) (.inr j)) a‖):
    (∀i j,‖actualLogSlopeAt Y (actualExpCartanLogPoint w) i j‖≤4*(1+4*r)*L/d)∧
    (∀i j,‖actualLogSlopeAt Y (actualExpCartanLogPoint w) i j-
      actualLogSlopeAt Y (actualExpCartanLogPoint l) i j‖≤16*r*L/d^2):=by
  have rad:‖w-l‖≤r:=by rw [←dist_eq_norm];exact W
  have r0:0≤r:=(norm_nonneg _).trans rad
  have convertSlope(x:CoeffPoint N)(RX:actualLogChartRegular Y x)(i j:Fin N):
      actualLogSlopeAt Y (actualExpCartanLogPoint x) i j=
        fourSlope Y (actualLogChartRatio x (.inl i) (.inr j)):=by
    unfold actualLogSlopeAt
    rw [actual_log_chart_ratio_eq]
    exact actual_slope_orientations Y _ (RX.2.2 i j) ny
  constructor
  · intro i j
    rw [convertSlope w R' i j]
    let s:=normalizedLetter Y (actualLogChartRatio w (.inl i) (.inr j))
    let t:=normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j))
    have H(a:Fin 4):‖chiralSlope (s a)‖≤((1+4*r)*L)/d:=by
      have E:‖s a-t a‖≤4*r*‖t a‖:=actual_normalized_letters_log_perturbation l w rhalf W i j a
      have F:‖s a‖≤‖s a-t a‖+‖t a‖:=by
        simpa only [sub_add_cancel] using norm_add_le (s a-t a) (t a)
      have G:‖s a‖≤(1+4*r)*L:=by
        have K:=mul_le_mul_of_nonneg_left (M i j a) (show 0≤4*r by positivity)
        linarith [M i j a]
      exact chiral_slope_separated_magnitude_bound d0 (clear i j a).2 G
    exact (four_slope_uniform_bound _ H).trans_eq (by ring)
  · intro i j
    rw [convertSlope w R' i j,convertSlope l R i j]
    let s:=normalizedLetter Y (actualLogChartRatio w (.inl i) (.inr j))
    let t:=normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j))
    have H(a:Fin 4):‖chiralSlope (s a)-chiralSlope (t a)‖≤(4*r*L)/d^2:=
      chiral_slope_separated_difference_bound d0 (clear i j a).2 (clear i j a).1
        ((actual_normalized_letters_log_perturbation l w rhalf W i j a).trans
          (mul_le_mul_of_nonneg_left (M i j a) (by positivity)))
    exact (four_slope_difference_uniform_bound _ _ H).trans_eq (by ring)

#print axioms actual_chiral_slope_log_ball_budgets
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
