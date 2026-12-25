import AdS4CFT3.ThermalHairBaldPositiveRegion
import AdS4CFT3.ThermalQuotientFirstBF

/-!
# The exact static BF quadratic threshold on the hyperbolic bald black hole

This is an interface with the pre-existing hypergeometric regular solution,
not a model with a postulated zero mode. The compact mode `qStatic` was
normalized by the Euler integral in the archival formalization. Here its
areal pullback is a nodeless Jacobi mode in the *quadratic-form* problem;
both asymptotic coefficients and the stronger derivative trace are proved.
This turns the abstract if-and-only-if criterion into the explicit
scale-covariant number log μ + 3 log 2. It is not a quasinormal-mode claim.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def qBFBaldStatic : ℝ → ℝ := qPull 1 qStatic

private lemma compact_pos {r : ℝ} (P : 0<r) : 0<qUAR 1 r := sq_pos_of_pos (div_pos zero_lt_one P)

lemma qBFBaldStatic_jet {r : ℝ} (P : 0<r) :
    HasDerivAt qBFBaldStatic (deriv qStatic (qUAR 1 r)*qUDr 1 r) r :=
  qPull_jet P.ne' (qStatic_diff (compact_pos P)).hasDerivAt

lemma qBFBaldStatic_dcont {r : ℝ} (P : 0<r) : ContinuousAt (deriv qBFBaldStatic) r := by
  have J := qUAR_jet 1 P.ne'
  have D := (qStatic_diff2 (compact_pos P)).continuousAt.comp J.continuousAt
  have H : ContinuousAt (qUDr 1) r :=
    (continuousAt_const.mul J.continuousAt).div continuousAt_id P.ne'
  apply (D.mul H).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds P] with t V using (qBFBaldStatic_jet V).deriv

lemma qBFBaldStatic_pos {r : ℝ} (P : 0<r) : 0<qBFBaldStatic r :=
  qStatic_pos (compact_pos P)

/-- Transform the radial momentum for any differentiable compact scalar;
there is no division by the horizon blackening factor. -/
lemma qBFCompactMomentum {r : ℝ} {v : ℝ → ℝ} (P : 0<r)
    (V : DifferentiableAt ℝ v (qUAR 1 r)) :
    qBFRadialMomentum (fun _ => 1) qBFBaldF (qPull 1 v) r=
      -2*(r-1/r)*deriv v (qUAR 1 r) := by
  rw [qBFRadialMomentum,qBFBald_ident,(qPull_jet P.ne' V.hasDerivAt).deriv]
  unfold qUDr qUAR
  field_simp [P.ne'] <;> ring

/-- Pullback of the compact Euler equation for general BF Jacobi fields.
The potential and lapse here are the physical ones, not compact weights. -/
theorem bf_compact_bald_transport {v : ℝ → ℝ} (V : ∀ u, 0<u → DifferentiableAt ℝ v u)
    (V2 : ∀ u, 0<u → DifferentiableAt ℝ (deriv v) u) (KG : ∀ u, u∈Ioo (0:ℝ) 1 → qKG v u=0) :
    QBFLoadedMode 1 (fun _ => 1) qBFBaldF (fun t => qBFBaldV t*qPull 1 v t) (qPull 1 v) := by
  refine ⟨fun _ p => (qPull_jet (zero_lt_one.trans p).ne' (V _ (compact_pos
    (zero_lt_one.trans p))).hasDerivAt).differentiableAt,?_⟩
  intro r p
  have P := zero_lt_one.trans p
  have U := qUAR_mem zero_lt_one p
  have D := ((V2 _ U.1).hasDerivAt.comp r (qUAR_jet 1 P.ne'))
  have W := ((hasDerivAt_id' r).fun_sub ((hasDerivAt_const r (1:ℝ)).fun_div (hasDerivAt_id' r) P.ne'))
  have E : qBFRadialMomentum (fun _ => 1) qBFBaldF (qPull 1 v) =ᶠ[𝓝 r]
      (fun t => -2*(t-1/t)*deriv v (qUAR 1 t)) := by
    filter_upwards [Ioi_mem_nhds P] with t T using qBFCompactMomentum T (V _ (compact_pos T))
  apply (((W.const_mul (-2)).fun_mul D).congr_of_eventuallyEq E).congr_deriv
  have K := KG _ U
  unfold qKG at K
  change -2*(1-(0*r-1*1)/r^2)*deriv v (qUAR 1 r)+
    -2*(r-1/r)*(deriv (deriv v) (qUAR 1 r)*qUDr 1 r) = -(9/4)*r^2*v (qUAR 1 r)
  calc
    _ = 4*(qUAR 1 r*(1-qUAR 1 r)*deriv (deriv v) (qUAR 1 r)-
        (1+qUAR 1 r)/2*deriv v (qUAR 1 r)) := by
      unfold qUDr qUAR; field_simp [P.ne'] <;> ring
    _ = 4*(-(9/(16*qUAR 1 r))*v (qUAR 1 r)) := by linarith only [K]
    _ = _ := by unfold qUAR; field_simp [P.ne'] <;> ring

theorem qBFBaldStatic_mode :
    QBFLoadedMode 1 (fun _ => 1) qBFBaldF (fun t => qBFBaldV t*qBFBaldStatic t) qBFBaldStatic :=
  bf_compact_bald_transport (fun _ => qStatic_diff) (fun _ => qStatic_diff2) (fun _ => qStatic_KG)

lemma qBFBaldStatic_X {r : ℝ} (P : 0<r) :
    qBFScaledX qBFBaldStatic r=qRed (qUAR 1 r) := by
  have H := qWeight_coord zero_lt_one P
  rw [Real.one_rpow] at H
  unfold qBFScaledX qBFBaldStatic qPull qStatic
  rw [←mul_assoc,H,one_mul]

lemma qBFBaldStatic_Y {r : ℝ} (P : 0<r) :
    qBFScaledY qBFBaldStatic r= -2*qUAR 1 r*deriv qRed (qUAR 1 r) := by
  have V := qBFBaldStatic_jet P
  have D := ((qRed_diff (compact_pos P)).hasDerivAt.comp r (qUAR_jet 1 P.ne'))
  have W := (qBFScaledX_jet P V.differentiableAt).unique
    (D.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds P] with t T using qBFBaldStatic_X T))
  change qBFScaledY qBFBaldStatic r/r=deriv qRed (qUAR 1 r)*qUDr 1 r at W
  unfold qUDr at W
  field_simp [P.ne'] at W
  linarith

/-- Inverse logarithmic control of the derivative, stronger than
convergence of the BF logarithmic slope itself. -/
lemma qBFBaldStatic_refined_slope :
    Tendsto (fun u : ℝ => qLarge u*(-2*u*deriv qRed u-1)) (𝓝[>]0) (𝓝 0) := by
  have W : Tendsto (fun u => qLarge u/qRed u) (𝓝[>]0) (𝓝 1) := by
    simpa only [add_zero,inv_div,inv_one] using (qRed_over_offset 0).inv₀ one_ne_zero
  have E := (W.mul qFlux_error_refined).const_mul (-2:ℝ)
  apply (show Tendsto (fun u => -2*(qLarge u/qRed u*((u*deriv qRed u+1/2)*qRed u)))
      (𝓝[>]0) (𝓝 0) by simpa using E).congr'
  filter_upwards [self_mem_nhdsWithin] with u U
  field_simp [(qRed_positive (show 0<u from U)).ne']; ring

theorem qBFBaldStatic_trace : QBFScalarTraceAt 1 qBFBaldStatic ⟨1,3*Real.log 2⟩ := by
  have I := qUAR_to_UV zero_lt_one
  have W : ∀ r : ℝ, 0<r → qCutScaleLog 1 r=qLarge (qUAR 1 r) := by
    intro r P
    simpa [qRadLog,qCutScaleLog] using qLog_coord zero_lt_one zero_lt_one P
  constructor
  · have L : Tendsto (fun u => qRed u-qLarge u) (𝓝[>]0) (𝓝 (3*Real.log 2)) := by
      simpa [qLarge,neg_div,sub_neg_eq_add] using qRed_trace
    apply (L.comp I).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r P
    simp only [Function.comp_apply,qBFBaldStatic_X P,W r P,one_mul]
  · apply (qBFBaldStatic_refined_slope.comp I).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r P
    simp only [Function.comp_apply,qBFBaldStatic_Y P,W r P]

/-- No shooting data, unknown regularity, or existence assumptions
remain on the critical massless hyperbolic metric. -/
theorem qBFBaldStatic_reference :
    QBFStabilityReference 1 1 (fun _ => 1) qBFBaldF qBFBaldV qBFBaldStatic ⟨1,3*Real.log 2⟩ := by
  refine ⟨zero_lt_one,one_ne_zero,qBFBaldStatic_trace,qBFBaldStatic_mode,
    fun _ p => (qBFBaldStatic_pos (zero_lt_one.trans p)).ne',qBFSuper_reference.principal,
    qBFSuper_reference.principalCont,?_,fun _ p => (qBFBaldStatic_dcont
      (zero_lt_one.trans p)).continuousWithinAt,qBFSuper_metric_trace,?_⟩
  · unfold qBFBaldV; fun_prop
  · obtain ⟨_,_,_,_,_,B,_,_⟩ := qBFSuper_reference.horizon
    exact ⟨1,_,_,(qBFBaldStatic_pos zero_lt_one).ne',tendsto_const_nhds,B,
      (qBFBaldStatic_jet zero_lt_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      (qBFBaldStatic_dcont zero_lt_one).tendsto.mono_left nhdsWithin_le_nhds⟩

/-- On the original bald black hole **every** finite renormalized
static BF trial energy is nonnegative iff κ≥log μ+3 log 2. The
two regulators need not be functionally tied to one another. -/
theorem bald_bf_exact_form_threshold {ι : Type*} {l : Filter ι} [NeBot l]
    {μ κ : ℝ} (M : 0<μ) {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>](1:ℝ))) (H : Tendsto hi l atTop) :
    (∀ (u : ℝ → ℝ) (a b E : ℝ), QBFQuadraticTrial 1 μ u a b →
      Tendsto (fun i => qBFRadialForm μ κ a (fun _ => 1) qBFBaldF qBFBaldV u (lo i) (hi i)) l (𝓝 E) →
        0≤E) ↔ Real.log μ + 3*Real.log 2 ≤ κ := by
  simpa only [QBFTrace.shift,qBFScaleShift,div_one,mul_one,add_comm (3*Real.log 2)] using
    (bf_nonnegative_form_iff_robin (κ:=κ) (qBFBaldStatic_reference.change_scale M) L H)

/-- An explicit actual radial mode with the exact energy on either
side of the transition. At the critical slope it is a null vector. -/
theorem bald_bf_exact_witness_energy {ι : Type*} {l : Filter ι} {μ κ : ℝ}
    (M : 0<μ) {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>](1:ℝ))) (H : Tendsto hi l atTop) :
    Tendsto (fun i => qBFRadialForm μ κ 1 (fun _ => 1) qBFBaldF qBFBaldV
      qBFBaldStatic (lo i) (hi i)) l (𝓝 (κ-(Real.log μ+3*Real.log 2))) := by
  simpa only [QBFTrace.shift,qBFScaleShift,div_one,mul_one,one_pow,add_comm (3*Real.log 2)] using
    (bf_ground_attains_threshold (κ:=κ) (qBFBaldStatic_reference.change_scale M) L H)

#print axioms qBFBaldStatic_reference
#print axioms bald_bf_exact_form_threshold
#print axioms bald_bf_exact_witness_energy
end
end AdS4CFT3.Scalar.Thermal
