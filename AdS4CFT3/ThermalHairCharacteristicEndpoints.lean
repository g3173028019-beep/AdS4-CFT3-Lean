import AdS4CFT3.ThermalHairCharacteristicWave

/-!
# Boundary work and horizon absorption for a general characteristic wave

The finite UV surface term is asymmetric in field and time velocity:
v p u' plus its polarized BF counterterm tends to −α_v β_u. This
order is crucial: after adding the Robin energy derivative, the work
is j times the velocity of the response, not its time derivative
times α. The r²(v_t)² term from tilting the slice vanishes at infinity,
while at a regular future horizon it is the surviving positive flux.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qCharCutWork (μ : ℝ) (u v : ℝ→ℝ) (r : ℝ) := 2*qBFCutCoeff 1 μ r*qBFScaledX u r*qBFScaledX v r

def qCharUVWork (μ κ α dα : ℝ) (D F u v : ℝ→ℝ) (r : ℝ) :=
  qBFRadialMomentum D F u r*v r+r^2*(v r)^2+qCharCutWork μ u v r+κ*α*dα

lemma qChar_cross_scaled {D F u v : ℝ→ℝ} {r : ℝ} (P : 0<r) :
    qBFRadialMomentum D F u r*v r=D r*(F r/r^2)*qBFScaledX v r*(qBFScaledY u r-3*qBFScaledX u r/2) := by
  unfold qBFRadialMomentum qBFScaledY
  rw [add_sub_cancel_left]; unfold qBFScaledX
  field_simp [P.ne']
  linear_combination (norm:=ring_nf) -(D r*F r*v r*deriv u r)*(qBFPowerSquare P)

lemma qChar_cut_split {D F u v : ℝ→ℝ} {μ α r : ℝ} (R : 0<r) (N : qCutScaleLog μ r≠0) :
    let X:=qBFScaledX u r; let Y:=qBFScaledY u r; let Z:=qBFScaledX v r; let l:=qCutScaleLog μ r
    qBFRadialMomentum D F u r*v r+qCharCutWork μ u v r=
      ((D r*(F r/r^2)-1)*l^2)*(Z/l)*(Y/l-3*(X/l)/2)+(Z/l)*(l*(Y-α))-(Z/l)*(X-α*l) := by
  dsimp only; rw [qChar_cross_scaled R]; unfold qCharCutWork qBFCutCoeff
  field_simp [N]; ring

lemma qChar_velocity_area_uv {μ : ℝ} {v : ℝ→ℝ} {y : QBFTrace} (M : 0<μ)
    (Y : QBFScalarTraceAt μ v y) : Tendsto (fun r=>r^2*(v r)^2) atTop (𝓝 0) := by
  have H:=((qBFTrace_normalized M Y.response).pow 2).mul (bf_log_pow_over_r M 2)
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),(qBFLog_toTop M).eventually (eventually_ne_atTop 0)] with r p n
  unfold qBFScaledX; field_simp [p.ne',n]
  linear_combination (norm:=ring_nf) ((v r)^2)*(qBFPowerSquare p)

theorem qChar_uv_boundary_work {R μ κ : ℝ} {D F U f u v : ℝ→ℝ} {z x y : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y) :
    Tendsto (qCharUVWork μ κ x.source y.source D F u v) atTop (𝓝 ((κ*x.source-x.response)*y.source)) := by
  have m:=A.scale
  have a:=qBFTrace_normalized m X.response; have b:=qBFTrace_normalized m Y.response
  have I:=tendsto_inv_atTop_zero.comp (qBFLog_toTop m)
  have h:Tendsto (fun r=>qBFScaledY u r/qCutScaleLog μ r) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (X.slope_limit m).mul I
  have S:=((A.metricTrace.mul b).mul (h.sub ((a.const_mul 3).div_const 2))).add (b.mul X.slope) |>.sub (b.mul X.response)
  simp only [zero_mul,mul_zero,zero_add,zero_sub] at S
  have H:Tendsto (fun r=>qBFRadialMomentum D F u r*v r+qCharCutWork μ u v r) atTop (𝓝 (-(y.source*x.response))):=by
    apply S.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),(qBFLog_toTop m).eventually (eventually_ne_atTop 0)] with r p n
    exact (qChar_cut_split (α:=x.source) p n).symm
  have J:=(H.add (qChar_velocity_area_uv m Y)).add_const (κ*x.source*y.source)
  convert J.congr' ?_ using 1
  · congr 1; ring
  filter_upwards with r; unfold qCharUVWork; ring

theorem qChar_horizon_work {R d p : ℝ} {D F u v : ℝ→ℝ} (A : QArealOpticalEnd R D F)
    (H : Tendsto (deriv u) (𝓝[>]R) (𝓝 p)) (V : Tendsto v (𝓝[>]R) (𝓝 d)) :
    Tendsto (fun r=>qBFRadialMomentum D F u r*v r+r^2*(v r)^2) (𝓝[>]R) (𝓝 (R^2*d^2)) := by
  have t:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have J:=((((t.pow 2).mul A.tip_zero).mul H).mul V).add ((t.pow 2).mul (V.pow 2))
  simp only [mul_zero,zero_mul,zero_add] at J
  apply J.congr'; filter_upwards with r; rw [qRadialMomentum_speed]

#print axioms qChar_uv_boundary_work
#print axioms qChar_horizon_work
end
end AdS4CFT3.Scalar.Thermal
