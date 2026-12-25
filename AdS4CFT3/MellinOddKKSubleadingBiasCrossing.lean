import AdS4CFT3.MellinOddKKCrossingBoundaryLayer
/-!
# Two-term position of the finite-shell sign reversal

The unique sign change of the quadratic three-row estimator has
1−x_m = √35/(6√m) + 6923/(7776 m) + o(1/m). The second
constant is sensitive to the finite-shell quadratic drift and to the
*fourth* true optical moment. Those two inputs would be absent in an
argument retaining only the leading competition. No third CFT row is
employed and no assumption about a true interior charge density is made.
-/
namespace AdS4CFT3.MellinOddKKSubleadingBiasCrossing
open Real Filter Set Finset
open scoped Topology
open MellinMixedKKInwardJets (jet h)
open MellinMixedKKOpticalMoments (moment tailMoment)
open MellinMixedKKPositiveEdgeData (actual_moments remainder_limit)
open MellinOddKKCrossingBoundaryLayer
open MellinOddKKEdgeCalibratedJets (δ₁ δ₂)
open MellinOddKKCalibratedEdgeBias (δ₁_scaled δ₂_scaled)
noncomputable section

/-- Splitting the positive remainder once more is exact at any interior
charge, rather than merely a differential identity at the edge. -/
theorem strip_tail {x:ℝ} (hx:0<x) (hu:x<1) (n:ℕ) :
    tailMoment x n = jet n + h x * tailMoment x (n+1) := by
  have a:=MellinMixedKKOpticalMoments.finite_split hx hu n
  have b:=MellinMixedKKOpticalMoments.finite_split hx hu (n+1)
  rw [sum_range_succ,pow_succ] at b
  rw [actual_moments]
  apply mul_left_cancel₀ (pow_ne_zero n (show h x≠0 by unfold h;linarith))
  linear_combination b - a

theorem fourth :
    Tendsto (fun m=>tailMoment (crossing m) 4) atTop (𝓝 (83/315)) := by
  have c:moment 4=83/315:=by
    rw [←actual_moments]
    exact MellinMixedKKInwardJets.first_six.2.2.2.2.1
  simpa only [Function.comp_def,c] using (remainder_limit 4).comp edge

theorem first_drift_identity (m:ℕ):(m:ℝ)*δ₁ m-1/3= -(3/2)*δ₁ m := by
  unfold δ₁;field_simp (disch:=positivity);ring

theorem first_drift_error :
    Tendsto (fun m:ℕ=>((m:ℝ)*δ₁ m-1/3)/gap m) atTop (𝓝 0) := by
  have sp:0<sqrt 35/6:=by positivity
  have U:=δ₁_scaled.div location sp.ne'
  have M:Tendsto (fun m:ℕ=>sqrt (m:ℝ)) atTop atTop:=tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have E:=(U.div_atTop M).const_mul (-(3/2):ℝ)
  rw [mul_zero] at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have mp:(0:ℝ)<m:=by exact_mod_cast hm
  have s:=sq_sqrt mp.le
  have sn:0<sqrt (m:ℝ):=sqrt_pos.mpr mp
  change -(3/2)*(((m:ℝ)*δ₁ m/(sqrt (m:ℝ)*gap m))/sqrt (m:ℝ))=_
  rw [first_drift_identity]
  field_simp [sn.ne',(gap_domain m).1.ne']
  linear_combination δ₁ m * s

/-- Identity whose limit gives the second displacement; no subtraction
of independently divergent quotients is performed. -/
theorem quartic_balance (m:ℕ) :
    (12/35)*(((m:ℝ)*gap m^2-35/36)/gap m)=
      ((m:ℝ)*δ₁ m-1/3)/gap m + (m:ℝ)*δ₂ m -
      ((m:ℝ)*gap m^2)*tailMoment (crossing m) 4 := by
  obtain ⟨hx,hu⟩:=(crossing_spec m).1
  have B:=balance m
  have T:=strip_tail hx hu 3
  rw [MellinMixedKKInwardJets.first_six.2.2.2.1] at T
  change tailMoment (crossing m) 3=12/35+gap m*tailMoment (crossing m) 4 at T
  rw [T] at B
  field_simp [(gap_domain m).1.ne']
  linear_combination 3780*(m:ℝ)*B

theorem square_displacement :
    Tendsto (fun m:ℕ=>((m:ℝ)*gap m^2-35/36)/gap m) atTop (𝓝 (6923/3888)) := by
  have E:=((first_drift_error.add δ₂_scaled).sub (squared_scale.mul fourth)).div_const (12/35)
  norm_num1 at E
  apply E.congr;intro m
  rw [←quartic_balance]
  ring

/-- Dimensionless edge scale and its positive branch. -/
def leading:ℝ:=sqrt 35/6
theorem leading_pos : 0<leading:=by unfold leading;positivity
theorem leading_sq : leading^2=35/36 := by
  unfold leading;rw [div_pow,sq_sqrt (by norm_num)];norm_num

theorem second_location :
    Tendsto (fun m:ℕ=>sqrt (m:ℝ)*(sqrt (m:ℝ)*gap m-leading))
      atTop (𝓝 (6923/7776)) := by
  have L:Tendsto (fun m:ℕ=>sqrt (m:ℝ)*gap m) atTop (𝓝 leading):=location
  have Both:=L.add (tendsto_const_nhds (x:=leading))
  have E:=(square_displacement.mul L).div Both (add_pos leading_pos leading_pos).ne'
  have t:(6923/3888:ℝ)*leading/(leading+leading)=6923/7776:=by field_simp [leading_pos.ne'];ring
  rw [t] at E
  apply E.congr;intro m
  have g:=gap_domain m
  have s:=sq_sqrt (Nat.cast_nonneg m:0≤(m:ℝ))
  have den:0<sqrt (m:ℝ)*gap m+leading:=add_pos_of_nonneg_of_pos (mul_nonneg (sqrt_nonneg _) g.1.le) leading_pos
  change (((m:ℝ)*gap m^2-35/36)/gap m*(sqrt (m:ℝ)*gap m))/(sqrt (m:ℝ)*gap m+leading)=_
  rw [←leading_sq]
  apply (div_eq_iff den.ne').2
  calc
    _ = ((sqrt (m:ℝ)*gap m)^2-leading^2)*sqrt (m:ℝ) := by
      rw [mul_pow,s]
      field_simp [g.1.ne']
    _ = _ := by ring

/-- An equivalent form with the unscaled physical charge coordinate. -/
theorem physical_displacement :
    Tendsto (fun m:ℕ=>(m:ℝ)*(1-crossing m-leading/sqrt (m:ℝ)))
      atTop (𝓝 (6923/7776)) := by
  apply second_location.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have mp:(0:ℝ)<m:=by exact_mod_cast hm
  have sq:=sq_sqrt mp.le
  change sqrt (m:ℝ)*(sqrt (m:ℝ)*gap m-leading)=_
  change _=(m:ℝ)*(gap m-leading/sqrt (m:ℝ))
  field_simp [(sqrt_pos.mpr mp).ne']
  linear_combination (sqrt (m:ℝ)*gap m-leading)*sq

#print axioms physical_displacement
end
end AdS4CFT3.MellinOddKKSubleadingBiasCrossing
