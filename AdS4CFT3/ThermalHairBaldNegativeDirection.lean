import AdS4CFT3.ThermalHairBaldRitz

/-!
# Explicit negative direction on the saturated-BF hyperbolic black hole

We evaluate the actual renormalized radial energy on a two-parameter
family, optimize its exact rational quadratic polynomial, and obtain
a regulator-independent negativity certificate for κ < 27941/13440
(in units μ=R_h=1). This is a **sufficient** condition with an explicit
physical test field, not an assertion that this finite-dimensional
bound equals the exact Robin threshold.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

lemma qBFRitzTrial_derivative (b c : ℝ) {r : ℝ} (P : 0<r) :
    deriv (qBFRitzTrial b c) r=(qBFRitzY c r-3*qBFRitzX b c r/2)/(r*r^(3/2:ℝ)) := by
  have E := qBFRitzTrial_Y b c P
  unfold qBFScaledY at E
  rw [qBFRitzTrial_X b c P] at E
  field_simp [P.ne',(Real.rpow_pos_of_pos P (3/2:ℝ)).ne'] <;> linear_combination (norm := ring_nf) 2*E

lemma qBFRitzTrial_test (b c : ℝ) : QBFQuadraticTrial 1 1 (qBFRitzTrial b c) 1 b := by
  constructor
  · intro r p; exact qBFRitzTrial_diff b c (zero_lt_one.trans p)
  · intro r p; have Q := zero_lt_one.trans (show 1<r from p)
    have H : deriv (qBFRitzTrial b c) =ᶠ[𝓝 r] (fun t =>
        (qBFRitzY c t-3*qBFRitzX b c t/2)/(t*t^(3/2:ℝ))) := by
      filter_upwards [Ioi_mem_nhds Q] with t z using qBFRitzTrial_derivative b c z
    apply (ContinuousAt.congr_of_eventuallyEq ?_ H).continuousWithinAt
    unfold qBFRitzY qBFRitzX qBFRitzI
    fun_prop (disch := positivity)
  · exact ⟨qBFRitzTrial b c 1,((qBFRitzTrial_diff b c zero_lt_one).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds⟩
  · exact (qBFRitzTrial_trace b c).response

lemma qBFRitz_density_cont (b c : ℝ) : ContinuousOn
    (qBFQuadraticDensity (fun _ => 1) qBFBaldF qBFBaldV (qBFRitzTrial b c)) (Ioi 0) := by
  intro r P
  have N : 0<r := P
  let f := qBFRitzTrial b c
  have E : qBFQuadraticDensity (fun _ => 1) qBFBaldF qBFBaldV f =ᶠ[𝓝 r] fun t =>
      ((1-qBFRitzI t)*(qBFRitzY c t-3*qBFRitzX b c t/2)^2 -
        9*(qBFRitzX b c t)^2/4)/t := by
    filter_upwards [Ioi_mem_nhds N] with t H
    apply (eq_div_iff H.ne').mpr
    rw [mul_comm _ t]; exact qBFRitzTrial_density b c H
  have I := (qBFRitzI_jet N).continuousAt
  have X := (qBFRitzX_jet b c N).continuousAt
  have Y : ContinuousAt (qBFRitzY c) r := continuousAt_const.sub (continuousAt_const.mul I)
  have K : ContinuousAt (fun t => ((1-qBFRitzI t)*(qBFRitzY c t-3*qBFRitzX b c t/2)^2 -
        9*(qBFRitzX b c t)^2/4)/t) r :=
    (((continuousAt_const.sub I).mul ((Y.sub ((continuousAt_const.mul X).div_const 2)).pow 2)).sub
      ((continuousAt_const.mul (X.pow 2)).div_const 4)).div continuousAt_id N.ne'
  exact (K.congr_of_eventuallyEq E).continuousWithinAt

lemma qBFRitz_bulk_integral (b c : ℝ) {lo hi : ℝ} (P : 0<lo) (Q : lo≤hi) :
    (∫ r in lo..hi, qBFQuadraticDensity (fun _ => 1) qBFBaldF qBFBaldV (qBFRitzTrial b c) r) =
      qBFRitzPrimitive b c hi-qBFRitzPrimitive b c lo := by
  have H : [[lo,hi]] ⊆ Ioi 0 := by rw [uIcc_of_le Q]; exact fun _ p => P.trans_le p.1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r p => qBFRitzPrimitive_jet b c (H p))
    (((qBFRitz_density_cont b c).mono H).intervalIntegrable)

lemma qBFRitzTail_limit (b c : ℝ) : Tendsto (qBFRitzTail b c) atTop (𝓝 0) := by
  have L : Tendsto (fun r : ℝ => Real.log r/r) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have B : Tendsto (fun r : ℝ => (Real.log r+b)/r) atTop (𝓝 0) := by
    apply (show Tendsto (fun r : ℝ => Real.log r/r+b*r⁻¹) atTop (𝓝 0) by
      simpa using L.add ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul b)).congr'
    filter_upwards with r; rw [add_div,div_eq_mul_inv b]
  have S : Tendsto (fun r => qBFRitzI r*(Real.log r+b)) atTop (𝓝 0) := by
    apply (show Tendsto (fun r : ℝ => ((Real.log r+b)/r)*r⁻¹) atTop (𝓝 0) by
      simpa using B.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r P; unfold qBFRitzI; field_simp [P.ne']
  have T : Tendsto (fun r => qBFRitzI r*(Real.log r+b)^2) atTop (𝓝 0) := by
    apply (show Tendsto (fun r : ℝ => ((Real.log r+b)/r)^2) atTop (𝓝 0) by
      simpa using B.pow 2).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r P; unfold qBFRitzI; field_simp [P.ne']
  have I := qBFRitzI_limit
  have E1 := (((T.const_mul (9/8:ℝ)).sub (S.const_mul (3/8:ℝ))).add (I.const_mul (2*c))).add
      (I.const_mul (5/16:ℝ))
  have E2 := ((((I.mul S).const_mul (21*c/8)).sub ((I.pow 2).const_mul (c^2))).sub
      ((I.pow 2).const_mul (35*c/32)))
  have H := (E1.add E2).add ((I.pow 3).mul_const (49*c^2/24))
  simp only [mul_zero,sub_zero,add_zero,zero_mul,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true] at H
  apply (show Tendsto _ atTop (𝓝 (0:ℝ)) from by convert H using 1 <;> norm_num).congr'
  filter_upwards with r
  unfold qBFRitzTail qBFRitzP1 qBFRitzP2
  ring

/-- The local counterterm cancels the physical UV divergence before
the horizon contribution is read. -/
lemma qBFRitz_uv (b c κ : ℝ) :
    Tendsto (fun r => qBFRitzPrimitive b c r+qBFPiconeCounter 1 (qBFRitzTrial b c) r+κ)
      atTop (𝓝 (κ-2*b)) := by
  let B := fun r => b+c*qBFRitzI r
  have BH : Tendsto B atTop (𝓝 b) := by simpa [B] using (qBFRitzI_limit.const_mul c).const_add b
  have L := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have H := (((qBFRitzTail_limit b c).sub (BH.const_mul 2)).sub ((BH.pow 2).mul L)).add_const κ
  have K : 0-2*b-b^2*0+κ=κ-2*b := by ring
  rw [K] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r P
  have U := zero_lt_one.trans P
  have N := (Real.log_pos P).ne'
  unfold qBFRitzPrimitive qBFPiconeCounter qBFCutCoeff qCutScaleLog qBFRitzX
  rw [qBFRitzTrial_X b c U]
  unfold qBFRitzX
  dsimp only [B,Function.comp_apply]
  field_simp [N]; ring

/-- Exact finite rational polynomial in the two trial coefficients. -/
def qBFRitzOffset (b c : ℝ) : ℝ :=
  3*b^2/8+3*b*c/8-13*b/8+11*c^2/24-29*c/32-5/16

lemma qBFRitz_horizon_value (b c : ℝ) :
    -2*b-qBFRitzPrimitive b c 1=qBFRitzOffset b c := by
  unfold qBFRitzPrimitive qBFRitzX qBFRitzTail qBFRitzP1 qBFRitzP2 qBFRitzI qBFRitzOffset
  norm_num; ring

/-- The full quadratic energy is an actual cutoff limit starting at the
regular horizon of the bald hyperbolic black hole. -/
theorem bald_bf_ritz_energy (b c κ : ℝ) :
    Tendsto (fun h => qBFRadialForm 1 κ 1 (fun _ => 1) qBFBaldF qBFBaldV
      (qBFRitzTrial b c) 1 h) atTop (𝓝 (κ+qBFRitzOffset b c)) := by
  have H := (qBFRitz_uv b c κ).sub_const (qBFRitzPrimitive b c 1)
  have E : κ-2*b-qBFRitzPrimitive b c 1=κ+qBFRitzOffset b c := by
    linear_combination qBFRitz_horizon_value b c
  rw [E] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r P
  unfold qBFRadialForm
  rw [qBFRitz_bulk_integral b c zero_lt_one P]
  ring

/-- Exact completion of squares, also proving the uniqueness of the
minimizing source-one trial profile in this two-dimensional class. -/
lemma qBFRitz_square_complete (b c : ℝ) :
    qBFRitzOffset b c+27941/13440 =
      (3/8)*(b-883/420+(c-9/70)/2)^2+(35/96)*(c-9/70)^2 := by
  unfold qBFRitzOffset
  ring

theorem qBFRitz_minimum (b c : ℝ) : -(27941/13440)≤qBFRitzOffset b c := by
  have H := qBFRitz_square_complete b c
  nlinarith [sq_nonneg (b-883/420+(c-9/70)/2),sq_nonneg (c-9/70)]

theorem qBFRitz_minimum_iff {b c : ℝ} :
    qBFRitzOffset b c= -(27941/13440) ↔ b=883/420 ∧ c=9/70 := by
  constructor
  · intro H
    have Q := qBFRitz_square_complete b c
    rw [H] at Q
    have C : c-9/70=0 := by
      nlinarith [sq_nonneg (b-883/420+(c-9/70)/2),sq_nonneg (c-9/70)]
    have B : b-883/420=0 := by rw [C] at Q; nlinarith [sq_nonneg (b-883/420)]
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩; norm_num [qBFRitzOffset]

/-- Explicit negative direction, in proper areal normalization, for all
κ below the displayed rational bound. -/
theorem bald_bf_explicit_negative_direction {κ : ℝ} (K : κ<27941/13440) :
    ∃ u : ℝ → ℝ, QBFQuadraticTrial 1 1 u 1 (883/420) ∧
      Tendsto (fun h => qBFRadialForm 1 κ 1 (fun _ => 1) qBFBaldF qBFBaldV u 1 h)
        atTop (𝓝 (κ-27941/13440)) ∧ κ-27941/13440<0 := by
  refine ⟨qBFRitzTrial (883/420) (9/70),qBFRitzTrial_test _ _,?_,sub_neg.mpr K⟩
  have H := bald_bf_ritz_energy (883/420) (9/70) κ
  rw [qBFRitz_minimum_iff.mpr ⟨rfl,rfl⟩] at H
  simpa only [sub_eq_add_neg] using H

#print axioms bald_bf_ritz_energy
#print axioms qBFRitz_minimum_iff
#print axioms bald_bf_explicit_negative_direction
end
end AdS4CFT3.Scalar.Thermal
