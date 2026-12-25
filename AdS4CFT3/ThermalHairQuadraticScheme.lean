import AdS4CFT3.ThermalHairBaldNegativeDirection
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scheme independence of the radial stability test

The quadratic counterterm is the second variation of the local BF mass
subtraction. Its finite shift at a change of scale is twice the
corresponding energy shift. Perturbing κ consistently therefore
preserves the full regulated-form limit, the nodeless reference problem,
and the explicit negative-direction certificate. The results include
finite cutoff gauges with an arbitrary moving lower endpoint.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

theorem QBFQuadraticTrial.change_scale {R μ ν a b : ℝ} {u : ℝ → ℝ}
    (M : 0<μ) (N : 0<ν) (T : QBFQuadraticTrial R μ u a b) :
    QBFQuadraticTrial R ν u a (b+a*qBFScaleShift μ ν) :=
  ⟨T.scalar,T.derivativeCont,T.horizon,qBFTrace_change M N T.trace⟩

lemma qBFlog_ratio_scales {μ ν : ℝ} (M : 0<μ) (N : 0<ν) :
    Tendsto (fun r => qCutScaleLog ν r/qCutScaleLog μ r) atTop (𝓝 1) := by
  have H := (tendsto_inv_atTop_zero.comp (qBFLog_toTop M)).const_mul (qBFScaleShift μ ν)
  apply (show Tendsto (fun r => 1-(qBFScaleShift μ ν)*(qCutScaleLog μ r)⁻¹)
      atTop (𝓝 1) by simpa only [Function.comp_apply,mul_zero,sub_zero] using H.const_sub 1).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),(qBFLog_toTop M).eventually (eventually_ne_atTop 0)] with r P X
  rw [qBFLog_change M N P]
  field_simp [X]

/-- The reference remains admissible at all positive subtraction
scales, even at the log-squared order needed to control the area metric
contribution to the quadratic form. -/
theorem QBFStabilityReference.change_scale {R μ ν : ℝ} {D F U f : ℝ → ℝ} {z : QBFTrace}
    (N : 0<ν) (A : QBFStabilityReference R μ D F U f z) :
    QBFStabilityReference R ν D F U f (z.shift (qBFScaleShift μ ν)) := by
  refine ⟨N,A.source,A.trace.change A.scale N,A.mode,A.nodeless,A.principal,
    A.principalCont,A.potentialCont,A.derivativeCont,?_,A.horizon⟩
  have E := A.metricTrace.mul ((qBFlog_ratio_scales A.scale N).pow 2)
  apply (show Tendsto (fun r => ((D r*(F r/r^2)-1)*(qCutScaleLog μ r)^2)*
      (qCutScaleLog ν r/qCutScaleLog μ r)^2) atTop (𝓝 0) by simpa using E).congr'
  filter_upwards [(qBFLog_toTop A.scale).eventually (eventually_ne_atTop 0)] with r K
  field_simp [K]

lemma qBFPiconeCounter_scale {μ ν a b : ℝ} {u : ℝ → ℝ} (M : 0<μ) (N : 0<ν)
    (T : Tendsto (fun r => qBFScaledX u r-a*qCutScaleLog μ r) atTop (𝓝 b)) :
    Tendsto (fun r => qBFPiconeCounter ν u r-qBFPiconeCounter μ u r) atTop
      (𝓝 (-qBFScaleShift μ ν*a^2)) := by
  have H := (qBFRawEnergy_scale 1 1 (fun _ => 0) u M N T).const_mul 2
  have K : 2*(-(1*qBFScaleShift μ ν)*a^2/2)= -qBFScaleShift μ ν*a^2 := by ring
  rw [K] at H
  apply H.congr'
  filter_upwards with r
  unfold qBFPiconeCounter qBFLocalEnergy
  ring

/-- Exact energy difference for arbitrary two cutoff endpoints: the
inner cutoff can move in any manner because the bulk integral cancels
identically. -/
theorem bf_quadratic_scheme_difference {ι : Type*} {l : Filter ι}
    {μ ν a b : ℝ} (κμ κν : ℝ) {D F U u : ℝ → ℝ} (M : 0<μ) (N : 0<ν)
    (T : Tendsto (fun r => qBFScaledX u r-a*qCutScaleLog μ r) atTop (𝓝 b))
    (lo : ι → ℝ) {hi : ι → ℝ} (H : Tendsto hi l atTop) :
    Tendsto (fun i => qBFRadialForm ν κν a D F U u (lo i) (hi i) -
        qBFRadialForm μ κμ a D F U u (lo i) (hi i)) l
      (𝓝 ((κν-κμ-qBFScaleShift μ ν)*a^2)) := by
  have C := ((qBFPiconeCounter_scale M N T).comp H).add_const ((κν-κμ)*a^2)
  have K : -qBFScaleShift μ ν*a^2+(κν-κμ)*a^2=(κν-κμ-qBFScaleShift μ ν)*a^2 := by ring
  rw [K] at C
  apply C.congr'
  filter_upwards with i
  unfold qBFRadialForm
  dsimp only [Function.comp_apply]
  ring

/-- Transport of a finite regulated form as opposed to a formal
substitution in the equations of motion. -/
theorem bf_quadratic_scheme_invariant {ι : Type*} {l : Filter ι}
    {μ ν κ a b E : ℝ} {D F U u : ℝ → ℝ} (M : 0<μ) (N : 0<ν)
    (T : Tendsto (fun r => qBFScaledX u r-a*qCutScaleLog μ r) atTop (𝓝 b))
    {lo hi : ι → ℝ} (H : Tendsto hi l atTop)
    (Q : Tendsto (fun i => qBFRadialForm μ κ a D F U u (lo i) (hi i)) l (𝓝 E)) :
    Tendsto (fun i => qBFRadialForm ν (κ+qBFScaleShift μ ν) a D F U u (lo i) (hi i)) l (𝓝 E) := by
  have J := bf_quadratic_scheme_difference (D:=D) (F:=F) (U:=U) κ (κ+qBFScaleShift μ ν) M N T lo H
  have K : (κ+qBFScaleShift μ ν-κ-qBFScaleShift μ ν)*a^2=0 := by ring
  rw [K] at J
  simpa only [zero_add,sub_add_cancel] using J.add Q

/-- The concrete variational certificate at an arbitrary physical UV
scale. Both the source and the finite trace of its negative direction
are supplied in that scale; no new radial trial integration is needed. -/
theorem bald_bf_negative_any_uv_scale {μ κ : ℝ} (M : 0<μ)
    (P : κ<Real.log μ+27941/13440) :
    ∃ u : ℝ → ℝ, QBFQuadraticTrial 1 μ u 1 (883/420+Real.log μ) ∧
      Tendsto (fun h => qBFRadialForm μ κ 1 (fun _ => 1) qBFBaldF qBFBaldV u 1 h)
        atTop (𝓝 (κ-Real.log μ-27941/13440)) ∧
      κ-Real.log μ-27941/13440<0 := by
  have K : κ-Real.log μ<27941/13440 := by linarith
  obtain ⟨u,T,Q,H⟩ := bald_bf_explicit_negative_direction K
  have E := T.change_scale zero_lt_one M
  have J := bf_quadratic_scheme_invariant (lo:=fun _ => 1) (hi:=id)
    zero_lt_one M T.trace tendsto_id Q
  have S : qBFScaleShift 1 μ=Real.log μ := by simp [qBFScaleShift]
  rw [S,sub_add_cancel] at J
  refine ⟨u,?_,J,H⟩
  simpa only [S,one_mul] using E

/-- A rigorous size comparison to the known bald BF reference value
3 log 2. The variational bound is strictly below it by less than
1/2000 in κ units: the rational sufficient condition is close but is
not the exact critical number. -/
theorem qBFRitz_threshold_gap :
    0<3*Real.log 2-27941/13440 ∧ 3*Real.log 2-27941/13440<1/2000 := by
  constructor
  · linarith only [Real.log_two_gt_d9]
  · linarith only [Real.log_two_lt_d9]

#print axioms bf_quadratic_scheme_invariant
#print axioms bald_bf_negative_any_uv_scale
#print axioms qBFRitz_threshold_gap
end
end AdS4CFT3.Scalar.Thermal
