import AdS4CFT3.TwistedABJMActualRadialSlopeLogBall
import AdS4CFT3.TwistedABJMActualCandidateCenterMargins
/-! # Mixed radial-exterior and near-diagonal genuine edge budgets

For unit flavor phases, log radius h≤1/16 and 0<d≤3/8, the only
candidate divisors requiring explicit angular clearance are the
compact radial links 1/2<ρ<2. Require their center normalized letters
to have clearance d+8h. Every trial link then has clearance d.
Use the decaying radial-exterior slope and perturbation bounds
outside the compact band, and the finite d bound only inside:
 small ρ≤1/2: m=16ρ, e=128 hρ
 large ρ≥2: m=16/ρ, e=128 h/ρ
 compact: m=10/d, e=32h/d².
This is a finite genuine profile-dependent pair budget, not an
assumed continuum density or nearest-neighbor saddle ansatz.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Metric
variable {N:ℕ}{Y:Flavors}

def actualCandidateRadialModulus(l:CoeffPoint N)(i j:Fin N):ℝ:=
  ‖actualLogChartRatio l (.inl i) (.inr j)‖

def actualCompactRadialClearance(Y:Flavors)(l:CoeffPoint N)(D:ℝ):Prop:=
  ∀i j:Fin N,1/2<actualCandidateRadialModulus l i j→actualCandidateRadialModulus l i j<2→
    ∀a:Fin 4,D≤‖1-normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a‖

def actualMixedRadialSlopeBudget(l:CoeffPoint N)(d:ℝ)(i j:Fin N):ℝ:=
  let ρ:=actualCandidateRadialModulus l i j
  if ρ≤1/2 then 16*ρ else if 2≤ρ then 16/ρ else 10/d

def actualMixedRadialSlopeChangeBudget(l:CoeffPoint N)(h d:ℝ)(i j:Fin N):ℝ:=
  let ρ:=actualCandidateRadialModulus l i j
  if ρ≤1/2 then 128*h*ρ else if 2≤ρ then 128*h/ρ else 32*h/d^2

theorem actual_mixed_radial_ball_clearance(U:∀a,‖Y a‖=1)
    (l w:CoeffPoint N){h d:ℝ}(h0:0≤h)(h16:h≤1/16)(d38:d≤3/8)
    (W:w∈closedBall l h)(P:actualCompactRadialClearance Y l (d+8*h)):
    actualCandidateDivisorClearance Y w d:=by
  intro i j a
  let t:=actualLogChartRatio l (.inl i) (.inr j)
  let s:=actualLogChartRatio w (.inl i) (.inr j)
  have B:=actual_radial_log_ball_ratio_size l w h0 h16 W i j
  change (3/4:ℝ)*‖t‖≤‖s‖∧‖s‖≤(5/4:ℝ)*‖t‖ at B
  change d≤‖1-normalizedLetter Y s a‖
  by_cases small:‖t‖≤1/2
  · have K:=complex_one_sub_norm_lower_small (normalizedLetter Y s a)
    rw [normalizedLetter_unit_modulus Y s U a] at K
    linarith [B.2]
  · by_cases large:2≤‖t‖
    · have K:=complex_one_sub_norm_lower_large (normalizedLetter Y s a)
      rw [normalizedLetter_unit_modulus Y s U a] at K
      linarith [B.1]
    · let x:=normalizedLetter Y s a
      let y:=normalizedLetter Y t a
      have E:‖x-y‖≤4*h*‖y‖:=actual_normalized_letters_log_perturbation l w (by linarith) W i j a
      have L:‖y‖≤2:=by rw [show ‖y‖=‖t‖ from normalizedLetter_unit_modulus Y t U a];linarith
      have D:‖x-y‖≤8*h:=
        (E.trans (mul_le_mul_of_nonneg_left L (by positivity :0≤4*h))).trans_eq (by ring)
      have Q:‖1-y‖≤‖1-x‖+‖x-y‖:=by
        simpa only [show 1-x+(x-y)=1-y by ring] using norm_add_le (1-x) (x-y)
      have H:d+8*h≤‖1-y‖:=P i j (lt_of_not_ge small) (lt_of_not_ge large) a
      change d≤‖1-x‖
      linarith

theorem actual_mixed_radial_ball_regular(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l:CoeffPoint N){h d:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)
    (P:actualCompactRadialClearance Y l (d+8*h)):
    ∀w∈closedBall l h,actualLogChartRegular Y w:=by
  intro w hw
  exact actual_log_positive_clearance_regular ny w d0
    (actual_mixed_radial_ball_clearance U l w h0 h16 d38 hw P)

theorem actual_compact_radial_edge_log_ball (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l w:CoeffPoint N){h d:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)
    (W:w∈closedBall l h)(R:actualLogChartRegular Y l)(R':actualLogChartRegular Y w)
    (i j:Fin N)(C:actualCandidateRadialModulus l i j≤2)
    (P:∀a:Fin 4,d≤‖1-normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a‖ ∧
      d≤‖1-normalizedLetter Y (actualLogChartRatio w (.inl i) (.inr j)) a‖):
    ‖actualLogSlopeAt Y (actualExpCartanLogPoint w) i j‖≤10/d∧
    ‖actualLogSlopeAt Y (actualExpCartanLogPoint w) i j-
      actualLogSlopeAt Y (actualExpCartanLogPoint l) i j‖≤32*h/d^2:=by
  let t:=actualLogChartRatio l (.inl i) (.inr j)
  let s:=actualLogChartRatio w (.inl i) (.inr j)
  have C':‖t‖≤2:=C
  have B:=actual_radial_log_ball_ratio_size l w h0 h16 W i j
  change (3/4:ℝ)*‖t‖≤‖s‖ ∧ ‖s‖≤(5/4:ℝ)*‖t‖ at B
  have TR:regular Y t:=by dsimp [t];rw [actual_log_chart_ratio_eq];exact R.2.2 i j
  have SR:regular Y s:=by dsimp [s];rw [actual_log_chart_ratio_eq];exact R'.2.2 i j
  have Eq(x:CoeffPoint N):actualLogSlopeAt Y (actualExpCartanLogPoint x) i j=
      tangentEdge Y (actualLogChartRatio x (.inl i) (.inr j)):=by
    unfold actualLogSlopeAt;rw [actual_log_chart_ratio_eq]
  rw [Eq,Eq]
  change ‖tangentEdge Y s‖≤10/d∧‖tangentEdge Y s-tangentEdge Y t‖≤32*h/d^2
  constructor
  · rw [actual_slope_orientations Y s SR ny]
    have H(a:Fin 4):‖chiralSlope (normalizedLetter Y s a)‖≤(5/2:ℝ)/d:=by
      apply chiral_slope_separated_magnitude_bound d0 (P a).2
      rw [normalizedLetter_unit_modulus Y s U a]
      linarith [B.2]
    exact (four_slope_uniform_bound _ H).trans_eq (by ring)
  · rw [actual_slope_orientations Y s SR ny,actual_slope_orientations Y t TR ny]
    have H(a:Fin 4):‖chiralSlope (normalizedLetter Y s a)-chiralSlope (normalizedLetter Y t a)‖≤8*h/d^2:=by
      apply chiral_slope_separated_difference_bound d0 (P a).2 (P a).1
      have D:=actual_normalized_letters_log_perturbation (Y:=Y) l w (by linarith : h≤1/2) W i j a
      rw [normalizedLetter_unit_modulus Y t U a] at D
      exact (D.trans (mul_le_mul_of_nonneg_left C' (show 0≤4*h by positivity))).trans_eq (by ring)
    exact (four_slope_difference_uniform_bound _ _ H).trans_eq (by ring)

theorem actual_mixed_radial_ball_edge_budget(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l:CoeffPoint N){h d:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)
    (P:actualCompactRadialClearance Y l (d+8*h)):
    ∀w∈closedBall l h,∀i j,
      ‖actualLogSlopeAt Y (actualExpCartanLogPoint w) i j‖≤actualMixedRadialSlopeBudget l d i j∧
      ‖actualLogSlopeAt Y (actualExpCartanLogPoint w) i j-
        actualLogSlopeAt Y (actualExpCartanLogPoint l) i j‖≤actualMixedRadialSlopeChangeBudget l h d i j:=by
  intro w hw i j
  have R:=actual_mixed_radial_ball_regular U ny l h0 h16 d0 d38 P
  have C:=actual_mixed_radial_ball_clearance U l w h0 h16 d38 hw P
  have C₀:=actual_mixed_radial_ball_clearance U l l h0 h16 d38 (mem_closedBall_self h0) P
  by_cases small:actualCandidateRadialModulus l i j≤1/2
  · simp only [actualMixedRadialSlopeBudget,actualMixedRadialSlopeChangeBudget,if_pos small]
    exact actual_radial_small_edge_log_ball U ny l w h0 h16 hw (R _ (mem_closedBall_self h0)) (R _ hw) i j small
  · by_cases large:2≤actualCandidateRadialModulus l i j
    · simp only [actualMixedRadialSlopeBudget,actualMixedRadialSlopeChangeBudget,if_neg small,if_pos large]
      exact actual_radial_large_edge_log_ball U ny l w h0 h16 hw (R _ (mem_closedBall_self h0)) (R _ hw) i j large
    · simp only [actualMixedRadialSlopeBudget,actualMixedRadialSlopeChangeBudget,if_neg small,if_neg large]
      exact actual_compact_radial_edge_log_ball U ny l w h0 h16 d0 hw (R _ (mem_closedBall_self h0))
        (R _ hw) i j (lt_of_not_ge large).le (fun a=>⟨C₀ i j a,C i j a⟩)

#print axioms actual_mixed_radial_ball_regular
#print axioms actual_mixed_radial_ball_edge_budget
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
