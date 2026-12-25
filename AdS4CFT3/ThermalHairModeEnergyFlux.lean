import AdS4CFT3.ThermalHairBaldAngularChannels

/-!
# Actual renormalized flux of a single separated scalar mode

Unlike a quotient of two independent reference fields, the on-shell
quadratic energy must also be evaluated when the source of the mode
itself is zero. This self-flux calculation never divides by the field
or by its BF coefficient. It is the boundary input needed for distinct
frequency sectors; a growing-mode exclusion additionally needs the
ingoing horizon flux and the signed frequency weight.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def qBFSelfFlux (D F u : ℝ→ℝ) (r : ℝ) := u r*qBFRadialMomentum D F u r

lemma qBFSelfFlux_scaled {D F u : ℝ→ℝ} {r : ℝ} (P : 0<r) :
    qBFSelfFlux D F u r=D r*(F r/r^2)*qBFScaledX u r*(qBFScaledY u r-3*qBFScaledX u r/2) := by
  unfold qBFSelfFlux qBFRadialMomentum qBFScaledY
  rw [add_sub_cancel_left]; unfold qBFScaledX
  field_simp [P.ne']; linear_combination (norm:=ring_nf) -(D r*F r*u r*deriv u r)*(qBFPowerSquare P)

lemma qBFSelfFlux_finite_split {μ α : ℝ} {D F u : ℝ→ℝ} {r : ℝ} (P : 0<r) (N : qCutScaleLog μ r≠0) :
    let X:=qBFScaledX u r; let Y:=qBFScaledY u r; let l:=qCutScaleLog μ r
    qBFSelfFlux D F u r+qBFPiconeCounter μ u r=
      ((D r*(F r/r^2)-1)*l^2)*(X/l)*(Y/l-3*(X/l)/2)+(X/l)*(l*(Y-α))-(X/l)*(X-α*l) := by
  dsimp only; rw [qBFSelfFlux_scaled P]; unfold qBFPiconeCounter qBFCutCoeff
  field_simp [N]; ring

/-- For κ-independent source/response (α,β), the geometric surface
plus the BF counterterm tends to −αβ; no nonvanishing hypothesis. -/
theorem bf_self_flux_renormalized {D F u : ℝ→ℝ} {μ : ℝ} {z : QBFTrace}
    (M : 0<μ) (T : QBFScalarTraceAt μ u z)
    (B : Tendsto (fun r=>(D r*(F r/r^2)-1)*(qCutScaleLog μ r)^2) atTop (𝓝 0)) :
    Tendsto (fun r=>qBFSelfFlux D F u r+qBFPiconeCounter μ u r) atTop (𝓝 (-(z.source*z.response))) := by
  have X:=qBFTrace_normalized M T.response
  have I:=tendsto_inv_atTop_zero.comp (qBFLog_toTop M)
  have Y:=(T.slope_limit M).mul I
  have V : Tendsto (fun r=>qBFScaledY u r/qCutScaleLog μ r) atTop (𝓝 0) := by simpa [div_eq_mul_inv] using Y
  have H:=((B.mul X).mul (V.sub ((X.const_mul 3).div_const 2))).add (X.mul T.slope) |>.sub (X.mul T.response)
  simp only [zero_mul,mul_zero,zero_add,zero_sub] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),(qBFLog_toTop M).eventually (eventually_ne_atTop 0)] with r p n
  exact (qBFSelfFlux_finite_split (α:=z.source) p n).symm

lemma qBFSelfFlux_slab {R a b : ℝ} {D F U u : ℝ→ℝ} (A : R<a) (B : a≤b)
    (J : QBFLoadedMode R D F (fun r=>U r*u r) u)
    (I : IntervalIntegrable (qBFQuadraticDensity D F U u) volume a b) :
    (∫ r in a..b,qBFQuadraticDensity D F U u r)=qBFSelfFlux D F u b-qBFSelfFlux D F u a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ I
  intro t h
  have P:=A.trans_le ((uIcc_of_le B) ▸ h : t∈Icc a b).1
  apply ((J.scalar t P).hasDerivAt.fun_mul (J.equation t P)).congr_deriv
  unfold qBFQuadraticDensity qBFJacobiPrincipal qBFRadialMomentum; ring

#print axioms bf_self_flux_renormalized
#print axioms qBFSelfFlux_slab
end
end AdS4CFT3.Scalar.Thermal
