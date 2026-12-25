import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
/-!
# A radial Ward identity at the four-dimensional BF bound

This independent analytic core proves that the logarithmic-mode dilation
flux is finite and vanishes without swapping the UV and family limits.
It isolates the sharp cancellation used when changing the cutoff gauge.
All the hypotheses here are asymptotic statements on scalar/metric fields;
the project bridge derives them for the actual nonlinear solution.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qCutScaleLog (μ r : ℝ) : ℝ := Real.log (r/μ)

/-- Universal homogeneous BF radial identity in physical variables.
Q=F/r², X=r^(3/2)φ, Y=r dX/dr, L=log(r/μ). -/
def qCutDilation (g r Q L X Y : ℝ) : ℝ :=
  (Y-X/L)^2/2 + (Q-1)*(Y-3*X/2)^2/2 + g*X^4/(4*r^3)

lemma qCutDilation_expand (g r Q L X Y : ℝ) :
    Q*(Y-3*X/2)^2/2 - 9*X^2/8 + g*X^4/(4*r^3)
      + X^2/(2*L^2) + (3/2-1/L)*X*Y =
      qCutDilation g r Q L X Y := by
  unfold qCutDilation
  by_cases N : L = 0
  · rw [N]; norm_num; ring
  · field_simp [N]; ring

private lemma qLogScaledFourth {μ : ℝ} (U : 0 < μ) :
    Tendsto (fun r => (qCutScaleLog μ r)^4 / r^3) atTop (𝓝 0) := by
  have Q := Real.tendsto_pow_log_div_mul_add_atTop μ 0 4 U.ne'
  have W := Q.comp (tendsto_id.atTop_div_const U)
  have K : Tendsto (fun r : ℝ => (qCutScaleLog μ r)^4/r) atTop (𝓝 0) := by
    apply W.congr'
    filter_upwards with r
    unfold qCutScaleLog
    dsimp only [Function.comp_apply,id_eq]
    field_simp [U.ne'] <;> simp
  have J := K.mul ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2)
  apply (show Tendsto (fun r => (qCutScaleLog μ r)^4/r*(r⁻¹)^2) atTop (𝓝 0) by simpa using J).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r P
  field_simp [P.ne'] <;> ring

/-- This limit is independent of the source and finite response, so it
also covers nonzero source, mixed, and bald data without division by α. -/
theorem qCutDilation_vanishes {g μ α β : ℝ} (U : 0 < μ) {X Z Q : ℝ → ℝ}
    (B : Tendsto (fun r => X r-α*qCutScaleLog μ r) atTop (𝓝 β))
    (F : Tendsto (fun r => qCutScaleLog μ r*(Z r-α)) atTop (𝓝 0))
    (G : Tendsto (fun r => (Q r-1)*(qCutScaleLog μ r)^2) atTop (𝓝 0)) :
    Tendsto (fun r => qCutDilation g r (Q r) (qCutScaleLog μ r) (X r) (Z r)) atTop (𝓝 0) := by
  let L := qCutScaleLog μ
  have H : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const U)
  have I := tendsto_inv_atTop_zero.comp H
  have N : ∀ᶠ r in atTop,L r ≠ 0 := H.eventually (eventually_ne_atTop 0)
  have XL : Tendsto (fun r => X r / L r) atTop (𝓝 α) := by
    have h := (B.mul I).add_const α
    apply (show Tendsto (fun r => (X r-α*L r)*(L r)⁻¹+α) _ (𝓝 α) by simpa using h).congr'
    filter_upwards [N] with r n; field_simp [n]; ring
  have Z0 : Tendsto Z atTop (𝓝 α) := by
    have h := (F.mul I).add_const α
    apply (show Tendsto (fun r => (L r*(Z r-α))*(L r)⁻¹+α) _ (𝓝 α) by simpa using h).congr'
    filter_upwards [N] with r n; field_simp [n];ring
  have ZL : Tendsto (fun r => Z r*(L r)⁻¹) atTop (𝓝 0) := by simpa using Z0.mul I
  have t1 := ((Z0.sub XL).pow 2).div_const 2
  have t2 := ((G.mul ((ZL.sub ((XL.const_mul 3).div_const 2)).pow 2))).div_const 2
  have t3 := ((((qLogScaledFourth U).mul (XL.pow 4)).const_mul g).div_const 4)
  have j := (t1.add t2).add t3
  apply (show Tendsto
      (fun r => (Z r-X r/L r)^2/2 +
        ((Q r-1)*(L r)^2)*((Z r*(L r)⁻¹-3*(X r/L r)/2)^2)/2 +
        (g*((L r)^4/r^3*(X r/L r)^4))/4) atTop (𝓝 0) by
    simpa [L] using j).congr'
  filter_upwards [N,eventually_gt_atTop (0:ℝ)] with r n P
  unfold qCutDilation
  change _ = (Z r-X r/L r)^2/2 + (Q r-1)*(Z r-3*X r/2)^2/2+g*(X r)^4/(4*r^3)
  field_simp [n,P.ne'] <;> ring


/-- The coefficient of the unique inverse-log subtraction making this
unrescaled dilational charge vanish for nonzero source is one.  In the
family of counterterms (3/4−c/(2L)) X² the uncancelled charge has a limit
(1−c)α²/2.  A finite shift in the source² potential cannot affect this
coefficient. -/
def qCutDilationC (c g r Q L X Y : ℝ) : ℝ :=
  Q*(Y-3*X/2)^2/2 - 9*X^2/8 + g*X^4/(4*r^3)
      + c*X^2/(2*L^2) + (3/2-c/L)*X*Y

lemma qCutDilationC_difference (c g r Q L X Y : ℝ) :
    qCutDilationC c g r Q L X Y - qCutDilation g r Q L X Y =
      (1-c)*((X/L)*Y-(X/L)^2/2) := by
  unfold qCutDilationC
  rw [←qCutDilation_expand]
  by_cases H : L=0
  · rw [H]; norm_num <;> ring
  · field_simp [H]; ring

theorem qCutDilationC_limit {g μ α β : ℝ} (c : ℝ) (U : 0 < μ) {X Z Q : ℝ → ℝ}
    (B : Tendsto (fun r => X r-α*qCutScaleLog μ r) atTop (𝓝 β))
    (F : Tendsto (fun r => qCutScaleLog μ r*(Z r-α)) atTop (𝓝 0))
    (G : Tendsto (fun r => (Q r-1)*(qCutScaleLog μ r)^2) atTop (𝓝 0)) :
    Tendsto (fun r => qCutDilationC c g r (Q r) (qCutScaleLog μ r) (X r) (Z r))
      atTop (𝓝 ((1-c)*α^2/2)) := by
  have H : Tendsto (qCutScaleLog μ) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const U)
  have I := tendsto_inv_atTop_zero.comp H
  have N := H.eventually (eventually_ne_atTop 0)
  have XL : Tendsto (fun r => X r/qCutScaleLog μ r) atTop (𝓝 α) := by
    apply (show Tendsto (fun r => (X r-α*qCutScaleLog μ r)*(qCutScaleLog μ r)⁻¹+α)
      atTop (𝓝 α) by simpa using (B.mul I).add_const α).congr'
    filter_upwards [N] with r n; field_simp [n]; ring
  have Z0 : Tendsto Z atTop (𝓝 α) := by
    apply (show Tendsto (fun r => (qCutScaleLog μ r*(Z r-α))*(qCutScaleLog μ r)⁻¹+α)
      atTop (𝓝 α) by simpa using (F.mul I).add_const α).congr'
    filter_upwards [N] with r n; field_simp [n];ring
  have J := (qCutDilation_vanishes (g:=g) U B F G).add
    (((XL.mul Z0).sub ((XL.pow 2).div_const 2)).const_mul (1-c))
  have E : 0+(1-c)*(α*α-α^2/2) = (1-c)*α^2/2 := by ring
  rw [E] at J
  apply J.congr'
  filter_upwards with r
  linear_combination -(qCutDilationC_difference c g r (Q r) (qCutScaleLog μ r) (X r) (Z r))

theorem qCutDilationC_zero_iff {g μ α β : ℝ} (c : ℝ) (U : 0 < μ) (A : α ≠ 0)
    {X Z Q : ℝ → ℝ}
    (B : Tendsto (fun r => X r-α*qCutScaleLog μ r) atTop (𝓝 β))
    (F : Tendsto (fun r => qCutScaleLog μ r*(Z r-α)) atTop (𝓝 0))
    (G : Tendsto (fun r => (Q r-1)*(qCutScaleLog μ r)^2) atTop (𝓝 0)) :
    Tendsto (fun r => qCutDilationC c g r (Q r) (qCutScaleLog μ r) (X r) (Z r))
      atTop (𝓝 0) ↔ c=1 := by
  have H := qCutDilationC_limit (g:=g) c U B F G
  constructor
  · intro K
    have EQ := tendsto_nhds_unique H K
    apply sub_eq_zero.mp
    have J : (1-c)*α^2=0 := by linarith
    have V := (mul_eq_zero.mp J).resolve_right (pow_ne_zero 2 A)
    linarith
  · rintro rfl
    simpa using H

#print axioms qCutDilation_vanishes
#print axioms qCutDilationC_zero_iff
end
end AdS4CFT3.Scalar.Thermal
