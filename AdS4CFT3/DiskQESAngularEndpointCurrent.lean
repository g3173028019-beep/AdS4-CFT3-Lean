import AdS4CFT3.DiskQESAngularGreen

/-!
# Endpoint fluxes and a bulk-source ring susceptibility

At the UV boundary the two individual homogeneous currents diverge
as 1/t. Their anchored combination has finite *unit* limiting
current. This is proved from its actual divided difference, rather
than setting the totalized formula at t=0. At the disk axis the
regular branch carries zero radial boundary work. These two facts
give the finite, unregulated energy of a Green response to a ring.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

def scaledJ (n t : ℝ) := -n*(n+t)*B n t

theorem scaled_current (n : ℝ) {t : ℝ} (tn : t≠0) : scaledJ n t=t*J n t := by
  unfold scaledJ J; field_simp [tn] <;> ring

theorem scaled_current_deriv_at_zero (n : ℝ) :
    HasDerivAt (scaledJ n) (n*(n^2-1)) 0 := by
  have H:=((hasDerivAt_id' (0:ℝ)).const_add n).const_mul (-n)
  have B0 : B n 0=1 := by simp [B,ratio]
  apply (H.fun_mul (BD n (x:=0) le_rfl zero_lt_one)).congr_deriv
  rw [B0]; ring

theorem anchor_flux_limit {n : ℝ} (hn : 1<n) : Tendsto (anchorFlux n) (𝓝[>] 0) (𝓝 1) := by
  let g:=fun t=> (scaledJ n t-scaledJ (-n) t)/wr n
  have D : HasDerivAt g 1 0 := by
    apply (((scaled_current_deriv_at_zero n).fun_sub (scaled_current_deriv_at_zero (-n))).div_const (wr n)).congr_deriv
    field_simp [(wr_pos hn).ne']; unfold wr; ring
  have g0 : g 0=0 := by simp [g,scaledJ,B,ratio]
  apply D.tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin] with t (tp:0<t)
  simp only [zero_add,g0,sub_zero,smul_eq_mul]
  unfold g anchorFlux; rw [scaled_current n tp.ne',scaled_current (-n) tp.ne']
  field_simp [tp.ne',(wr_pos hn).ne'] <;> ring

theorem anchor_work_vanishes {n : ℝ} (hn : 1<n) :
    Tendsto (fun t=>anchorMode n t*anchorFlux n t) (𝓝[>] 0) (𝓝 0) := by
  have A:=(regulated_anchors hn).2.2.1.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  simpa only [(regulated_anchors hn).1,zero_mul] using A.mul (anchor_flux_limit hn)

theorem axis_current_zero {n : ℝ} (hn : 1<n) : Tendsto (J n) (𝓝[<] 1) (𝓝 0) := by
  have C : ContinuousAt (B n) 1 := (ratioD (x:=1) (by norm_num)).continuousAt.rpow_const (Or.inr (by positivity))
  have A : ContinuousAt (fun t:ℝ=>(n+t)/t) 1 :=
    (continuousAt_const.add continuousAt_id).div continuousAt_id (by norm_num)
  have V : ContinuousAt (J n) 1 := (A.const_mul (-n)).mul C
  have E : J n 1=0 := by simp [J,B,ratio,Real.zero_rpow (by linarith only [hn] : n/2≠0)]
  rw [←E]; exact V.continuousWithinAt.tendsto

#print axioms anchor_flux_limit
#print axioms axis_current_zero
end AdS4CFT3.DiskQES.Angular
