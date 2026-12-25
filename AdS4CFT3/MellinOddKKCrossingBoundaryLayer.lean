import AdS4CFT3.MellinOddKKUniqueBiasCrossing
/-!
# Location and orientation of the finite-shell bias crossing

The unique interior zero x_m of the three-row density estimator moves
towards the maximum-charge edge. Its displacement has the *determined*
scale m(1−x_m)^2→35/36, or √m(1−x_m)→√35/6. The square-root scale comes
from balancing the finite-shape first coefficient against the first
omitted optical coefficient, not from a presumed power counting ansatz.
Both the side of the error and the shift are derived.
-/
namespace AdS4CFT3.MellinOddKKCrossingBoundaryLayer
open Real Set Filter
open scoped Topology
open MellinMixedKKInwardJets (jet h)
open MellinMixedKKOpticalMoments (tailMoment)
open MellinMixedKKPhysicalChargeDensity
open MellinOddKKEdgeCalibratedJets
open MellinOddKKCalibratedEdgeBias (mismatch exact_bias δ₁_scaled δ₂_scaled)
open MellinOddKKUniqueBiasCrossing (score strict factored unique_crossing score_eq_zero)
noncomputable section

def crossing (m:ℕ):ℝ:=Classical.choose (unique_crossing m).exists

theorem crossing_spec (m:ℕ):crossing m∈Set.Ioo (0:ℝ) 1 ∧ mismatch m (crossing m)=0 :=
  Classical.choose_spec (unique_crossing m).exists

theorem orientation (m:ℕ) {x:ℝ} (hx:x∈Set.Ioo (0:ℝ) 1) :
    (x<crossing m→predicted (calibrated m) 3 x<physical x) ∧
    (crossing m<x→physical x<predicted (calibrated m) 3 x) := by
  have v:=crossing_spec m
  have z:= (score_eq_zero v.1).2 v.2
  have hp:0<h x:=by unfold h;linarith [hx.2]
  have yp:=(MellinMixedKKAllEdgeOrders.ydomain hx.1 hx.2).1
  have cp:0<K*x^6*MellinMixedKKAllEdgeOrders.y x:=by positivity [K_pos,hx.1]
  have e:=MellinOddKKCalibratedEdgeBias.physical_bias m hx.1 hx.2
  rw [factored m hx] at e
  constructor <;> intro side
  · have S:=strict m hx v.1 side
    rw [z] at S
    exact sub_neg.mp (e.trans_lt (mul_neg_of_pos_of_neg cp (mul_neg_of_pos_of_neg (pow_pos hp _) S)))
  · have S:=strict m v.1 hx side
    rw [z] at S
    exact sub_pos.mp (e.symm ▸ mul_pos cp (mul_pos (pow_pos hp _) S))

def gap (m:ℕ):ℝ:=h (crossing m)

theorem gap_domain (m:ℕ) : 0<gap m ∧ gap m<1 := by
  obtain ⟨⟨a,b⟩,_⟩:=crossing_spec m
  unfold gap h;constructor <;> linarith

/-- The identity at the zero, before any asymptotics. -/
theorem balance (m:ℕ) :
    gap m^2*tailMoment (crossing m) 3=δ₁ m+gap m*δ₂ m := by
  have v:=crossing_spec m
  have z:= (score_eq_zero v.1).2 v.2
  unfold score at z
  change δ₁ m/gap m^2 + δ₂ m/gap m-tailMoment (crossing m) 3=0 at z
  field_simp [(gap_domain m).1.ne'] at z
  linarith

theorem below {x:ℝ} (hx:x∈Set.Ioo (0:ℝ) 1) :
    12/35 ≤ tailMoment x 3 := by
  have c:=MellinMixedKKInwardJets.first_six.2.2.2.1
  rw [MellinMixedKKPositiveEdgeData.actual_moments] at c
  exact c.symm.le.trans (MellinMixedKKPositiveEdgeData.tail_bounds hx.1 hx.2 3).1

theorem gap_estimate (m:ℕ) : gap m^2 ≤ (δ₁ m+δ₂ m)/(12/35) := by
  apply (le_div_iff₀ (show (0:ℝ)<12/35 by norm_num)).2
  have A:=below (crossing_spec m).1
  have B:=mul_le_mul_of_nonneg_left A (sq_nonneg (gap m))
  have B' : gap m^2*(12/35)≤ δ₁ m+gap m*δ₂ m := B.trans_eq (balance m)
  have D:=mul_le_mul_of_nonneg_right (gap_domain m).2.le (δ₂_pos m).le
  rw [one_mul] at D
  exact B'.trans (add_le_add_right D (δ₁ m))

theorem gap_zero:Tendsto gap atTop (𝓝 0) := by
  have D: Tendsto (fun m=>(δ₁ m+δ₂ m)/(12/35)) atTop (𝓝 0):=by
    simpa using ((MellinOddKKCalibratedEdgeBias.vanish δ₁ δ₁_scaled).add
      (MellinOddKKCalibratedEdgeBias.vanish δ₂ δ₂_scaled)).div_const (12/35)
  have Z:Tendsto (fun m=>gap m^2) atTop (𝓝 0):=squeeze_zero (fun m=>sq_nonneg _) gap_estimate D
  have root:=continuous_sqrt.continuousAt.tendsto.comp Z
  simpa only [Function.comp_def,sqrt_zero,sqrt_sq (gap_domain _).1.le] using root

theorem edge:Tendsto crossing atTop (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have E:=(tendsto_const_nhds (x:=(1:ℝ))).sub gap_zero
    rw [sub_zero] at E
    apply E.congr;intro m;unfold gap h;ring
  · exact .of_forall fun m=>(crossing_spec m).1.2

theorem squared_scale:Tendsto (fun m:ℕ=>(m:ℝ)*gap m^2) atTop (𝓝 (35/36)) := by
  have R:=MellinOddKKCalibratedEdgeBias.true_cubic edge
  have D:=δ₁_scaled.add (gap_zero.mul δ₂_scaled)
  have E:=D.div R (show (12/35:ℝ)≠0 by norm_num)
  norm_num1 at E
  apply E.congr
  intro m
  have p:0<tailMoment (crossing m) 3:=lt_of_lt_of_le (by norm_num) (below (crossing_spec m).1)
  change ((m:ℝ)*δ₁ m+gap m*((m:ℝ)*δ₂ m))/tailMoment (crossing m) 3=(m:ℝ)*gap m^2
  apply (div_eq_iff p.ne').2
  linear_combination - (m:ℝ)*balance m

/-- The constant √35/6 pertains to this bias zero, not to the support
of the complete (unknown) finite-twist distribution. -/
theorem location:Tendsto (fun m:ℕ=>sqrt (m:ℝ)*gap m) atTop (𝓝 (sqrt 35/6)) := by
  have L:=continuous_sqrt.continuousAt.tendsto.comp squared_scale
  have C:sqrt (35/36)=sqrt 35/6:=by rw [sqrt_div (by norm_num)];norm_num
  rw [C] at L
  apply L.congr;intro m
  change sqrt ((m:ℝ)* gap m^2)=_
  rw [sqrt_mul (Nat.cast_nonneg _),sqrt_sq (gap_domain m).1.le]

#print axioms orientation
#print axioms location
end
end AdS4CFT3.MellinOddKKCrossingBoundaryLayer
