import AdS4CFT3.TwistedABJMActualEqualPairedSionSaddle
import AdS4CFT3.TwistedABJMActualEqualPairedSaddleOddDirections
/-! # Physical angular boundary exclusion and full paired stationarity

At the true finite saddle, if some δ_i reaches the upper cutoff A,
all its pair angle averages are nonnegative, and the genuine self
factor alone contributes more than kR to the original real row.
The radial coordinate is bounded by R, hence that real row is
strictly positive. The inward odd mirrored direction then strictly
increases the actual angular saddle energy, contradicting its
maximum. Odd symmetry excludes the lower wall too.

Both real and angular box points are therefore strict interior.
All odd directional derivatives vanish. Since the actual gradients
are mirror-odd and every color gradient is tested by its paired
direction, all true phase and real row gradients vanish, including
the fixed mirror color when N is odd.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set Filter
variable {N k:ℕ}

theorem actual_equal_paired_wall_real_row_pos(S:ActualEqualPairedControlledSaddle N k)(i:Fin N)
    (I:S.δ i=S.angleBox):
    0<actualEqualPairedRealRow k S.x S.δ i:=by
  have X:= (actual_paired_odd_box_mem S.radialBox S.x).mp S.x_mem
  have D:= (actual_paired_odd_box_mem S.angleBox S.δ).mp S.δ_mem
  have A:=actual_paired_odd_box_allowed N S.angleBox_upper S.δ_mem
  have NR(j:Fin N):0≤actualEqualPairedR S.x S.δ i j:=by
    apply actual_equal_angle_real_nonnegative _ _ (actual_paired_angle_allowed_avg _ A i j)
    have E:|S.δ j|≤S.angleBox:=by
      rw [←Real.norm_eq_abs]
      exact (norm_le_pi_norm S.δ j).trans D.1
    unfold actualPairedAngleAvg
    rw [I]
    linarith [(abs_le.mp E).1]
  have Self:actualEqualPairedR S.x S.δ i i=actualPrincipalRealMatter actualEqualPrincipalAngles 0 S.angleBox:=by
    unfold actualEqualPairedR actualPairedRadialDiff actualPairedAngleAvg
    rw [sub_self,I,show (S.angleBox+S.angleBox)/2=S.angleBox by ring]
  have Rle:actualEqualPairedR S.x S.δ i i≤∑j:Fin N,actualEqualPairedR S.x S.δ i j:=
    single_le_sum (fun j _=>NR j) (mem_univ i)
  have Xle: |S.x i|≤S.radialBox:=by
    rw [←Real.norm_eq_abs]
    exact (norm_le_pi_norm S.x i).trans X.1
  have B:-(S.radialBox)≤S.x i:=(abs_le.mp Xle).1
  have K:=mul_le_mul_of_nonneg_left B (show 0≤(k:ℝ) by positivity)
  unfold actualEqualPairedRealRow
  rw [Self] at Rle
  linarith [S.self_wall]

theorem actual_equal_paired_saddle_no_upper_angle_wall(S:ActualEqualPairedControlledSaddle N k):
    ∀i:Fin N,S.δ i<S.angleBox:=by
  have A0:0<S.angleBox:=by linarith [S.angleBox_lower,Real.pi_pos]
  have D:‖S.δ‖≤S.angleBox∧actualPairedOdd S.δ:=(actual_paired_odd_box_mem _ _).mp S.δ_mem
  have X:actualPairedOdd S.x:=((actual_paired_odd_box_mem _ _).mp S.x_mem).2
  have A:=actual_paired_odd_box_allowed N S.angleBox_upper S.δ_mem
  intro i
  have L:S.δ i≤S.angleBox:=(le_abs_self _).trans (by rw [←Real.norm_eq_abs];exact (norm_le_pi_norm _ _).trans D.1)
  by_contra! H
  have I:S.δ i=S.angleBox:=le_antisymm L H
  let d:ActualPairedRealPoint N:= -actualPairedMirrorDirection i
  let f(t:ℝ):ℝ:=actualEqualPairedEnergy k S.x (actualPairedLine S.δ d t)
  have Dodd:actualPairedOdd d:=actual_paired_odd_neg _ (actual_paired_mirror_direction_odd i)
  have V(t:ℝ)(T:t∈Icc 0 S.angleBox):actualPairedLine S.δ d t∈actualPairedOddBox N S.angleBox:=
    (actual_paired_odd_box_mem _ _).mpr ⟨actual_paired_mirror_inward_box S.δ D.2 _ A0 D.1 i I T,
      actual_paired_line_odd S.δ d D.2 Dodd t⟩
  have M:IsMaxOn f (Icc 0 S.angleBox) 0:=by
    intro t T
    unfold f
    rw [actual_paired_line_zero]
    exact S.saddle S.x S.x_mem (actualPairedLine S.δ d t) (V t T)
  have F:=actual_equal_paired_energy_angle_direction_deriv k S.x S.δ d A
  have W:0<actualEqualPairedRealRow k S.x S.δ i:=actual_equal_paired_wall_real_row_pos S i I
  let g:=actualEqualPairedAngleGradient k S.x S.δ
  have G:actualPairedOdd g:=actual_equal_paired_angle_gradient_odd k S.x S.δ X D.2 A
  have P:∑j:Fin N,g j*d j= -2*g i:=by
    unfold d
    simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
    rw [actual_paired_odd_direction_pairing g G i]
    ring
  have Q:0<∑j:Fin N,g j*d j:=by
    rw [P]
    have E: g i<0:=div_neg_of_neg_of_pos (neg_lt_zero.mpr W) (by positivity)
    linarith
  have Cone:S.angleBox∈posTangentConeAt (Icc (0:ℝ) S.angleBox) 0:=by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add,segment_eq_Icc A0.le]
  have FF:HasDerivAt f (∑j:Fin N,g j*d j) 0:=F
  have Contr:=M.isLocalMaxOn.hasFDerivWithinAt_nonpos FF.hasFDerivAt.hasFDerivWithinAt Cone
  have Z:(∑j:Fin N,g j*d j)*S.angleBox≤0:=by simpa [mul_comm] using Contr
  exact (not_le_of_gt (mul_pos Q A0)) Z

theorem actual_equal_paired_saddle_angle_interior(S:ActualEqualPairedControlledSaddle N k):
    ‖S.δ‖<S.angleBox:=by
  have A0:0<S.angleBox:=by linarith [S.angleBox_lower,Real.pi_pos]
  have U:=actual_equal_paired_saddle_no_upper_angle_wall S
  have D:=((actual_paired_odd_box_mem _ _).mp S.δ_mem).2
  apply (pi_norm_lt_iff A0).mpr
  intro i
  rw [Real.norm_eq_abs]
  have L:=U i.rev
  rw [D i] at L
  exact abs_lt.mpr ⟨by linarith,U i⟩

theorem actual_paired_line_odd_box_eventually(R:ℝ)(x d:ActualPairedRealPoint N)
    (X:actualPairedOdd x)(D:actualPairedOdd d)(H:‖x‖<R):
    ∀ᶠt in 𝓝 (0:ℝ),actualPairedLine x d t∈actualPairedOddBox N R:=by
  have C:ContinuousAt (fun t:ℝ=>‖actualPairedLine x d t‖) 0:=
    (actual_paired_line_continuous x d).norm.continuousAt
  have H':‖actualPairedLine x d 0‖<R:=by rwa [actual_paired_line_zero]
  have E:=C.eventually (eventually_lt_nhds H')
  filter_upwards [E] with t T
  exact (actual_paired_odd_box_mem R _).mpr ⟨T.le,actual_paired_line_odd x d X D t⟩

theorem actual_equal_paired_saddle_radial_stationarity(S:ActualEqualPairedControlledSaddle N k):
    ∀i:Fin N,actualEqualPairedPhaseGradient k S.x S.δ i=0:=by
  have X:=((actual_paired_odd_box_mem _ _).mp S.x_mem).2
  have D:=((actual_paired_odd_box_mem _ _).mp S.δ_mem).2
  have A:=actual_paired_odd_box_allowed N S.angleBox_upper S.δ_mem
  let g:=actualEqualPairedPhaseGradient k S.x S.δ
  have G:actualPairedOdd g:=actual_equal_paired_phase_gradient_odd k S.x S.δ X D A
  intro i
  let d:=actualPairedMirrorDirection i
  let f(t:ℝ):ℝ:=actualEqualPairedEnergy k (actualPairedLine S.x d t) S.δ
  have Near:=actual_paired_line_odd_box_eventually S.radialBox S.x d X (actual_paired_mirror_direction_odd i) S.x_interior
  have M:IsLocalMin f 0:=by
    unfold IsLocalMin
    filter_upwards [Near] with t T
    unfold f
    rw [actual_paired_line_zero]
    exact S.saddle (actualPairedLine S.x d t) T S.δ S.δ_mem
  have E:=M.hasDerivAt_eq_zero (actual_equal_paired_energy_radial_direction_deriv k S.x S.δ d A)
  change (∑j:Fin N,g j*d j)=0 at E
  rw [actual_paired_odd_direction_pairing g G i] at E
  change g i=0
  linarith

theorem actual_equal_paired_saddle_angle_stationarity(S:ActualEqualPairedControlledSaddle N k):
    ∀i:Fin N,actualEqualPairedRealRow k S.x S.δ i=0:=by
  have X:=((actual_paired_odd_box_mem _ _).mp S.x_mem).2
  have D:=((actual_paired_odd_box_mem _ _).mp S.δ_mem).2
  have A:=actual_paired_odd_box_allowed N S.angleBox_upper S.δ_mem
  have Interior:=actual_equal_paired_saddle_angle_interior S
  let g:=actualEqualPairedAngleGradient k S.x S.δ
  have G:actualPairedOdd g:=actual_equal_paired_angle_gradient_odd k S.x S.δ X D A
  intro i
  let d:=actualPairedMirrorDirection i
  let f(t:ℝ):ℝ:=actualEqualPairedEnergy k S.x (actualPairedLine S.δ d t)
  have Near:=actual_paired_line_odd_box_eventually S.angleBox S.δ d D (actual_paired_mirror_direction_odd i) Interior
  have M:IsLocalMax f 0:=by
    unfold IsLocalMax
    filter_upwards [Near] with t T
    unfold f
    rw [actual_paired_line_zero]
    exact S.saddle S.x S.x_mem (actualPairedLine S.δ d t) T
  have E:=M.hasDerivAt_eq_zero (actual_equal_paired_energy_angle_direction_deriv k S.x S.δ d A)
  change (∑j:Fin N,g j*d j)=0 at E
  rw [actual_paired_odd_direction_pairing g G i] at E
  have E':g i=0:=by linarith
  unfold g actualEqualPairedAngleGradient at E'
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp E').resolve_right (by positivity:2*Real.pi≠0))

#print axioms actual_equal_paired_saddle_angle_interior
#print axioms actual_equal_paired_saddle_radial_stationarity
#print axioms actual_equal_paired_saddle_angle_stationarity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
