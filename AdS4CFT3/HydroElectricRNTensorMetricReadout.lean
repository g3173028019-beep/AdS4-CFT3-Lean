import AdS4CFT3.HydroElectricRNTensorPhysicalWave
import AdS4CFT3.HydroElectricRNTensorPhysicalCounterterm
/-!
# The cutoff expression assembled from the metric and the intrinsic Einstein term
With unit boundary shear amplitude the mixed Brown--York variation is
the unit spacetime normal times the radial logarithmic derivative, minus
the boundary curvature counterterm. The source metric lives at fixed
Schwarzschild time, so its derivative includes the ingoing time shift λ/U.
Restoring h also fixes the normalization of the stress Kubo coefficient.
-/
noncomputable section
set_option maxHeartbeats 260000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Measurement
open Kernel Germ Radial Trace Readout Dimensional

def metricCut {a:ℝ} (hot:a<3) (h:ℝ) (lam:ℂ) (r:ℝ) :=
  let U:=Equation.background a h r
  let Y:=bulkField hot h lam r
  (r:ℂ)^3*(Real.sqrt U:ℂ)*(lam/(U:ℂ)+deriv (bulkField hot h lam) r/Y)-(r:ℂ)^3*lam^2/(U:ℂ)

theorem measured_at_cutoff {a h r:ℝ} (hot:a<3) (hp:0<h) (hr:h<r) (lam:ℂ)
    (src:bulkField hot h lam r≠0) :
    metricCut hot h lam r=(h:ℂ)^3*byCut a (slope hot (lam/(h:ℂ))) (lam/(h:ℂ)) (h/r) := by
  let u:=h/r;let l:=lam/(h:ℂ);let V:=slope hot l;let f:=Tensor.black a u;let s:=Real.sqrt f
  let Y:=field V l u;let W:=velocity V l u
  have rp:=hp.trans hr;have hu:u∈Ico (0:ℝ) 1:=⟨(div_pos hp rp).le,(div_lt_one rp).mpr hr⟩
  have fp:0<f:=Tensor.black_positive hot hu;have sp:0<s:=Real.sqrt_pos_of_pos fp
  have sq:((s:ℂ))^2=(f:ℂ):=by exact_mod_cast Real.sq_sqrt fp.le
  have yn:Y≠0:=src;have fc:(f:ℂ)≠0:=Complex.ofReal_ne_zero.mpr fp.ne'
  have sc:(s:ℂ)≠0:=Complex.ofReal_ne_zero.mpr sp.ne';have rc:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have hc:(h:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hp.ne'
  have U:Equation.background a h r=r^2*f:=rfl
  have root:Real.sqrt (Equation.background a h r)=r*s:=by rw [U,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq rp.le]
  unfold metricCut;dsimp only;rw [root,U,(bulk_derivative hot rp.ne' lam).deriv]
  unfold byCut canonical
  change (r:ℂ)^3*((r*s:ℝ):ℂ)*(lam/((r^2*f:ℝ):ℂ)+(-(h:ℂ)/(r:ℂ)^2*W)/Y)-
    (r:ℂ)^3*lam^2/((r^2*f:ℝ):ℂ)=(h:ℂ)^3*((((-(f:ℂ)*W+l*Y)/((u:ℂ)^2*Y)-l^2/(u:ℂ))+l^2/(u:ℂ))/(s:ℂ)-l^2/((u:ℂ)*(f:ℂ)))
  unfold l u;push_cast
  rw [←sq];field_simp [rc,hc,sc,yn];ring

theorem metric_source_at_infinity {a h:ℝ} (hot:a<3) (lam:ℂ) :
    Tendsto (bulkField hot h lam) atTop (𝓝 1) := by
  let l:=lam/(h:ℂ);let V:=slope hot l
  have z:Tendsto (fun r:ℝ=>h/r) atTop (𝓝 0):=by simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul h
  have F:ContinuousAt (field V l) 0:=(field_derivative V l 0).continuousAt
  have H:=F.tendsto.comp z;rw [source_zero] at H;exact H

theorem physical_metric_limit {a h:ℝ} (hot:a<3) (hp:0<h) (lam:ℂ) :
    Tendsto (metricCut hot h lam) atTop (𝓝 ((h:ℂ)^3*response hot (lam/(h:ℂ)))) := by
  let l:=lam/(h:ℂ);let V:=slope hot l
  have z:Tendsto (fun r:ℝ=>h/r) atTop (𝓝 0):=by simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul h
  have zv:Tendsto (fun r:ℝ=>h/r) atTop (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.mpr
    ⟨z,(eventually_gt_atTop (0:ℝ)).mono fun r hr=>div_pos hp hr⟩
  have H:=((physical_stress_limit a V l).comp zv).const_mul ((h:ℂ)^3)
  apply H.congr'
  filter_upwards [eventually_gt_atTop h,(metric_source_at_infinity (h:=h) hot lam).eventually_ne one_ne_zero] with r hr src
  exact (measured_at_cutoff hot hp hr lam src).symm

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Measurement
