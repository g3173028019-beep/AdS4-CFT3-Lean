import AdS4CFT3.TwistedABJMActualComplexRadialSlopeDecay
/-! # Actual complex slope and derivative variation on radial exterior log balls

For physical unit phases and sup-log radius h≤1/16, every root
ratio is perturbed in relative norm by ≤4h≤1/4. A center pair with
ρ≤1/2 stays safely small; a center pair with ρ≥2 stays large.
Using the true exact rational chiral-slope difference and cancellation
of the constant large-letter part, the trial oriented slope has norm
≤16ρ or 16/ρ respectively, and its variation is ≤128hρ or 128h/ρ.
The constants are deliberately uniform; no angular small-divisor
estimate is needed for these radial exterior pairs.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Metric
variable {N:ℕ}{Y:Flavors}

theorem actual_radial_log_ball_ratio_size(l w:CoeffPoint N){h:ℝ}
    (h0:0≤h)(h16:h≤1/16)(W:w∈closedBall l h)(i j:Fin N):
    (3/4:ℝ)*‖actualLogChartRatio l (.inl i) (.inr j)‖≤
      ‖actualLogChartRatio w (.inl i) (.inr j)‖ ∧
    ‖actualLogChartRatio w (.inl i) (.inr j)‖≤
      (5/4:ℝ)*‖actualLogChartRatio l (.inl i) (.inr j)‖:=by
  let t:=actualLogChartRatio l (.inl i) (.inr j)
  let s:=actualLogChartRatio w (.inl i) (.inr j)
  have E:‖s-t‖≤4*h*‖t‖:=actual_log_chart_ratio_perturbation l w (by linarith) W (.inl i) (.inr j)
  have E':‖s-t‖≤(1/4:ℝ)*‖t‖:=E.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have P:‖s‖≤‖s-t‖+‖t‖:=by simpa only [sub_add_cancel] using norm_add_le (s-t) t
  have Q:‖t‖≤‖s-t‖+‖s‖:=by
    have H:=norm_add_le (t-s) s
    rwa [sub_add_cancel,norm_sub_rev] at H
  change (3/4:ℝ)*‖t‖≤‖s‖ ∧ ‖s‖≤(5/4:ℝ)*‖t‖
  exact ⟨by linarith,by linarith⟩

theorem chiral_slope_asymmetric_clearance_difference {u v:ℂ}{a b E:ℝ}
    (a0:0<a)(b0:0<b)(A:a≤‖1-u‖)(B:b≤‖1-v‖)(D:‖u-v‖≤E):
    ‖chiralSlope u-chiralSlope v‖≤E/(a*b):=by
  have nu:1-u≠0:=norm_pos_iff.mp (a0.trans_le A)
  have nv:1-v≠0:=norm_pos_iff.mp (b0.trans_le B)
  rw [chiral_slope_exact_difference nu nv,norm_div,norm_mul]
  have J:0<‖1-u‖*‖1-v‖:=mul_pos (a0.trans_le A) (b0.trans_le B)
  have K:a*b≤‖1-u‖*‖1-v‖:=mul_le_mul A B b0.le (norm_nonneg _)
  exact (div_le_div_of_nonneg_right D J.le).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans D) (mul_pos a0 b0) K)

theorem actual_radial_small_edge_log_ball (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l w:CoeffPoint N){h:ℝ}(h0:0≤h)(h16:h≤1/16)(W:w∈closedBall l h)
    (R:actualLogChartRegular Y l)(R':actualLogChartRegular Y w)(i j:Fin N)
    (Small:‖actualLogChartRatio l (.inl i) (.inr j)‖≤1/2):
    ‖actualLogSlopeAt Y (actualExpCartanLogPoint w) i j‖≤
      16*‖actualLogChartRatio l (.inl i) (.inr j)‖ ∧
    ‖actualLogSlopeAt Y (actualExpCartanLogPoint w) i j-
      actualLogSlopeAt Y (actualExpCartanLogPoint l) i j‖≤
      128*h*‖actualLogChartRatio l (.inl i) (.inr j)‖:=by
  let t:=actualLogChartRatio l (.inl i) (.inr j)
  let s:=actualLogChartRatio w (.inl i) (.inr j)
  have TR:regular Y t:=by dsimp [t];rw [actual_log_chart_ratio_eq];exact R.2.2 i j
  have SR:regular Y s:=by dsimp [s];rw [actual_log_chart_ratio_eq];exact R'.2.2 i j
  have E:=actual_radial_log_ball_ratio_size l w h0 h16 W i j
  change (3/4:ℝ)*‖t‖≤‖s‖ ∧ ‖s‖≤(5/4:ℝ)*‖t‖ at E
  have st:‖s‖≤5/8:=by linarith [E.2,Small]
  have Eq(x:CoeffPoint N):actualLogSlopeAt Y (actualExpCartanLogPoint x) i j=
      tangentEdge Y (actualLogChartRatio x (.inl i) (.inr j)):=by
    unfold actualLogSlopeAt;rw [actual_log_chart_ratio_eq]
  rw [Eq,Eq]
  change ‖tangentEdge Y s‖≤16*‖t‖ ∧ ‖tangentEdge Y s-tangentEdge Y t‖≤128*h*‖t‖
  constructor
  · have H:=actual_complex_edge_small_radial_bound s U ny SR (by linarith)
    apply H.trans
    rw [div_le_iff₀ (show 0<1-‖s‖ by linarith)]
    nlinarith [E.2,mul_nonneg (norm_nonneg t) (show 0≤5/8-‖s‖ by linarith)]
  · rw [actual_slope_orientations Y s SR ny,actual_slope_orientations Y t TR ny]
    have H(a:Fin 4):
        ‖chiralSlope (normalizedLetter Y s a)-chiralSlope (normalizedLetter Y t a)‖≤32*h*‖t‖:=by
      have A:3/8≤‖1-normalizedLetter Y s a‖:=by
        have K:=complex_one_sub_norm_lower_small (normalizedLetter Y s a)
        rw [normalizedLetter_unit_modulus Y s U a] at K
        linarith
      have B:1/2≤‖1-normalizedLetter Y t a‖:=by
        have K:=complex_one_sub_norm_lower_small (normalizedLetter Y t a)
        rw [normalizedLetter_unit_modulus Y t U a] at K
        linarith
      have D:=actual_normalized_letters_log_perturbation (Y:=Y) l w (by linarith : h≤1/2) W i j a
      rw [normalizedLetter_unit_modulus Y t U a] at D
      apply (chiral_slope_asymmetric_clearance_difference (by norm_num) (by norm_num) A B D).trans
      have NN:0≤h*‖t‖:=by positivity
      rw [div_le_iff₀ (by norm_num : 0<(3/8:ℝ)*(1/2))]
      nlinarith
    exact (four_slope_difference_uniform_bound _ _ H).trans_eq (by ring)

theorem actual_radial_large_edge_log_ball (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l w:CoeffPoint N){h:ℝ}(h0:0≤h)(h16:h≤1/16)(W:w∈closedBall l h)
    (R:actualLogChartRegular Y l)(R':actualLogChartRegular Y w)(i j:Fin N)
    (Large:2≤‖actualLogChartRatio l (.inl i) (.inr j)‖):
    ‖actualLogSlopeAt Y (actualExpCartanLogPoint w) i j‖≤
      16/‖actualLogChartRatio l (.inl i) (.inr j)‖ ∧
    ‖actualLogSlopeAt Y (actualExpCartanLogPoint w) i j-
      actualLogSlopeAt Y (actualExpCartanLogPoint l) i j‖≤
      128*h/‖actualLogChartRatio l (.inl i) (.inr j)‖:=by
  let t:=actualLogChartRatio l (.inl i) (.inr j)
  let s:=actualLogChartRatio w (.inl i) (.inr j)
  have TR:regular Y t:=by dsimp [t];rw [actual_log_chart_ratio_eq];exact R.2.2 i j
  have SR:regular Y s:=by dsimp [s];rw [actual_log_chart_ratio_eq];exact R'.2.2 i j
  have E:=actual_radial_log_ball_ratio_size l w h0 h16 W i j
  change (3/4:ℝ)*‖t‖≤‖s‖ ∧ ‖s‖≤(5/4:ℝ)*‖t‖ at E
  have lt:2≤‖t‖:=Large
  have tp:0<‖t‖:=by linarith
  have sp:1<‖s‖:=by linarith [E.1,lt]
  have Eq(x:CoeffPoint N):actualLogSlopeAt Y (actualExpCartanLogPoint x) i j=
      tangentEdge Y (actualLogChartRatio x (.inl i) (.inr j)):=by
    unfold actualLogSlopeAt;rw [actual_log_chart_ratio_eq]
  rw [Eq,Eq]
  change ‖tangentEdge Y s‖≤16/‖t‖ ∧ ‖tangentEdge Y s-tangentEdge Y t‖≤128*h/‖t‖
  constructor
  · have H:=actual_complex_edge_large_radial_bound s U ny SR sp
    apply H.trans
    rw [div_le_div_iff₀ (sub_pos.mpr sp) tp]
    linarith [E.1,lt]
  · rw [actual_slope_orientations Y s SR ny,actual_slope_orientations Y t TR ny]
    have H(a:Fin 4):
        ‖chiralSlope (normalizedLetter Y s a)-chiralSlope (normalizedLetter Y t a)‖≤32*h/‖t‖:=by
      have A:‖t‖/4≤‖1-normalizedLetter Y s a‖:=by
        have K:=complex_one_sub_norm_lower_large (normalizedLetter Y s a)
        rw [normalizedLetter_unit_modulus Y s U a] at K
        linarith [E.1,lt]
      have B:‖t‖/2≤‖1-normalizedLetter Y t a‖:=by
        have K:=complex_one_sub_norm_lower_large (normalizedLetter Y t a)
        rw [normalizedLetter_unit_modulus Y t U a] at K
        linarith
      have D:=actual_normalized_letters_log_perturbation (Y:=Y) l w (by linarith : h≤1/2) W i j a
      rw [normalizedLetter_unit_modulus Y t U a] at D
      apply (chiral_slope_asymmetric_clearance_difference (by positivity) (by positivity) A B D).trans
      have tn:‖t‖≠0:=ne_of_gt tp
      field_simp [tn] <;> ring_nf <;> exact le_rfl
    exact (four_slope_difference_uniform_bound _ _ H).trans_eq (by ring)

#print axioms actual_radial_small_edge_log_ball
#print axioms actual_radial_large_edge_log_ball
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
