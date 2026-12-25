import AdS4CFT3.ThermalHairPiconeCore

/-!
# The finite boundary coefficient in the BF ground-state form

The surface term in the ground-state transform is not finite by itself.
The metric approaches AdS and the reference function has the strong
logarithmic BF trace. Evaluating the *same* local inverse-log subtraction
as in the physical mass, with its second-variation factor two, gives
the boundary coefficient −β_f/α_f. Adding the mixed boundary potential
therefore yields (κ−β_f/α_f) α_u². The amplitude of u may be zero.

Importantly, the UV computation does not require rate estimates for the
trial-function derivative: only its physical logarithmic trace enters.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qBFPiconeCounter (μ : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  2*qBFCutCoeff 1 μ r*(qBFScaledX u r)^2

def qBFPiconeSurface (μ κ α : ℝ) (D F f u : ℝ → ℝ) (r : ℝ) : ℝ :=
  qBFGroundPrimitive D F f u r+qBFPiconeCounter μ u r+κ*α^2

lemma qBFLogSlopeRatio {f : ℝ → ℝ} {r : ℝ} (P : 0<r) (N : f r≠0) :
    qBFScaledY f r/qBFScaledX f r-3/2=r*deriv f r/f r := by
  unfold qBFScaledY qBFScaledX
  field_simp [N,(Real.rpow_pos_of_pos P (3/2:ℝ)).ne']; ring

lemma qBFPiconePrimitive_scaled {D F f u : ℝ → ℝ} {r : ℝ} (P : 0<r) (N : f r≠0) :
    qBFGroundPrimitive D F f u r = D r*(F r/r^2)*(qBFScaledX u r)^2*
      (qBFScaledY f r/qBFScaledX f r-3/2) := by
  rw [qBFLogSlopeRatio P N]
  unfold qBFGroundPrimitive qBFRadialMomentum qBFScaledX
  rw [mul_pow,qBFPowerSquare P]
  field_simp [P.ne',N] <;> ring

/-- Separated finite logarithmic difference: the metric error multiplies
a bounded BF ratio, while the apparent finite source is exactly the
constant term in the reference trace. -/
lemma qBFPiconeSurface_split {μ r : ℝ} (a : ℝ) {D F f u : ℝ → ℝ}
    (P : 0<r) (N : f r≠0) (L : qCutScaleLog μ r≠0) :
    qBFGroundPrimitive D F f u r+qBFPiconeCounter μ u r =
      ((D r*(F r/r^2)-1)*(qCutScaleLog μ r)^2)*
        (qBFScaledX u r/qCutScaleLog μ r)^2*(qBFScaledY f r/qBFScaledX f r-3/2)+
      (qBFScaledX u r/qCutScaleLog μ r)^2*
        (qCutScaleLog μ r*(qBFScaledY f r-a) -
          (qBFScaledX f r-a*qCutScaleLog μ r))/(qBFScaledX f r/qCutScaleLog μ r) := by
  rw [qBFPiconePrimitive_scaled P N]
  have X : qBFScaledX f r≠0 := mul_ne_zero (Real.rpow_pos_of_pos P _).ne' N
  unfold qBFPiconeCounter qBFCutCoeff
  field_simp [X,L]; ring

private lemma qBFTrace_slope_quotient {μ : ℝ} {f : ℝ → ℝ} {z : QBFTrace} (M : 0<μ)
    (N : z.source≠0) (Z : QBFScalarTraceAt μ f z) :
    Tendsto (fun r => qBFScaledY f r/qBFScaledX f r) atTop (𝓝 0) := by
  have Q := qBFTrace_normalized M Z.response
  have T := qBFLog_toTop M
  have A : Tendsto (fun r => qBFScaledY f r*(qCutScaleLog μ r)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      (Z.slope_limit M).mul (tendsto_inv_atTop_zero.comp T)
  have K := A.div Q N
  apply (show Tendsto (fun r =>
    qBFScaledY f r*(qCutScaleLog μ r)⁻¹/(qBFScaledX f r/qCutScaleLog μ r)) atTop (𝓝 0) by
    simpa only [zero_div,Pi.div_def] using K).congr'
  filter_upwards [T.eventually (eventually_ne_atTop 0)] with r H
  by_cases X : qBFScaledX f r=0
  · simp [X]
  · field_simp [H,X]

private lemma qBFTrace_eventually_nonvanishing {μ : ℝ} {f : ℝ → ℝ} {z : QBFTrace}
    (M : 0<μ) (N : z.source≠0) (Z : QBFScalarTraceAt μ f z) :
    ∀ᶠ r in atTop, f r≠0 := by
  have E := (qBFTrace_normalized M Z.response).eventually_ne N
  filter_upwards [E] with r H
  intro K; apply H
  simp [qBFScaledX,K]

/-- The renormalized ground-state surface has a finite limit *regardless*
of whether the bulk trial energy has a limit. No source-normalization
assumption on the test function u is required. -/
theorem bf_picone_finite_surface {μ κ au bu : ℝ} {D F f u : ℝ → ℝ} {z : QBFTrace}
    (M : 0<μ) (N : z.source≠0) (Z : QBFScalarTraceAt μ f z)
    (U : Tendsto (fun r => qBFScaledX u r-au*qCutScaleLog μ r) atTop (𝓝 bu))
    (G : Tendsto (fun r => (D r*(F r/r^2)-1)*(qCutScaleLog μ r)^2) atTop (𝓝 0)) :
    Tendsto (qBFPiconeSurface μ κ au D F f u) atTop (𝓝 ((κ-z.response/z.source)*au^2)) := by
  have Xu := (qBFTrace_normalized M U).pow 2
  have Xf := qBFTrace_normalized M Z.response
  have S := (qBFTrace_slope_quotient M N Z).sub_const (3/2:ℝ)
  have H := (((G.mul Xu).mul S).add ((Xu.mul (Z.slope.sub Z.response)).div Xf N)).add_const (κ*au^2)
  have Q : 0*(au^2)*(0-3/2)+au^2*(0-z.response)/z.source+κ*au^2=
      (κ-z.response/z.source)*au^2 := by ring
  rw [Q] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),qBFTrace_eventually_nonvanishing M N Z,
    (qBFLog_toTop M).eventually (eventually_ne_atTop 0)] with r P X L
  unfold qBFPiconeSurface
  simpa only [Pi.div_apply] using congrArg (fun x => x+κ*au^2)
    (qBFPiconeSurface_split (D:=D) (F:=F) (u:=u) z.source P X L).symm

/-- The finite stability threshold transforms with the physical Robin
coupling and is therefore independent of the arbitrary UV scale. -/
theorem bf_robin_gap_scale_invariant {z : QBFTrace} (N : z.source≠0) (κ η : ℝ) :
    (κ+η)-(z.shift η).response/(z.shift η).source=κ-z.response/z.source := by
  unfold QBFTrace.shift
  field_simp [N]; ring

#print axioms bf_picone_finite_surface
#print axioms bf_robin_gap_scale_invariant
end
end AdS4CFT3.Scalar.Thermal
