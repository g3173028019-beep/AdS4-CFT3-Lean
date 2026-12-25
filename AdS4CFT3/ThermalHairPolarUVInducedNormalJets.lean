import AdS4CFT3.ThermalHairPolarUVAllStressReadouts

/-!
# Normal derivatives of the true radial-gauge metric at the conformal boundary

The little-o of the induced lapse and area cannot simply be differentiated.
Use the decaying Euler forces to obtain genuine jets before cancelling the
gauge terms in the relative extrinsic curvature.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton Real
open scoped Topology

theorem radius_decay74 {c K : ℝ} (c1 : 1<c) {f : ℝ→ℂ}
    (bd : ∀r,c≤r → ‖f r‖≤K/r^(7/4:ℝ)) : Tendsto (fun r : ℝ=>(r:ℂ)*f r) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have t:=tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4))
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _
    (show Tendsto (fun r : ℝ=>K*(r^(3/4:ℝ))⁻¹) atTop (𝓝 0) by simpa only [Function.comp_def,mul_zero] using t.const_mul K)
  filter_upwards [eventually_ge_atTop c] with r e
  have rp:=zero_lt_one.trans (c1.trans_le e)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  apply (mul_le_mul_of_nonneg_left (bd r e) rp.le).trans_eq
  rw [show (7/4:ℝ)=1+3/4 by norm_num,Real.rpow_add rp,Real.rpow_one]
  field_simp [rp.ne',(Real.rpow_pos_of_pos rp (3/4:ℝ)).ne'] <;> ring

theorem metric_derivative_readout {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    (Z : ∀ r,R<r → 0<qOrbitSlope D S r) {z m h : ℂ} {w : ℝ→Vec}
    (W : ∀r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) (M : MetricNormals w z m h) :
    Tendsto (fun r : ℝ=>(r:ℂ)^2*deriv (fun u=>w u 0) r) atTop (𝓝 (-h)) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)^2*deriv (fun u=>w u 2) r) atTop (𝓝 (h/2)) := by
  let y:=coordinates w;let f:=fun r=>remainder g γ lam D S φ z r (y r)
  have B:=true_bounded A F Z W
  obtain ⟨c,c1,rc,K,k,bd⟩:=(true_metric_force A F Z W).tail
  have F0:Tendsto (fun r : ℝ=>(r:ℂ)*f r 0) atTop (𝓝 0):=radius_decay74 c1 (fun r e=>(bd r e).1)
  have F2:Tendsto (fun r : ℝ=>(r:ℂ)*f r 2) atTop (𝓝 0):=radius_decay74 c1 (fun r e=>(bd r e).2.1)
  have HH:Tendsto (fun r : ℝ=>(r:ℂ)^2*deriv (fun u=>w u 0) r) atTop (𝓝 (-h)):=by
    apply (show Tendsto (fun r : ℝ=> -( (r:ℂ)*w r 0)+(r:ℂ)*f r 0) atTop (𝓝 (-h)) by simpa only [add_zero] using M.time.neg.add F0).congr'
    filter_upwards [eventually_gt_atTop R] with r er
    have j:HasDerivAt (fun r=>w r 0) ((r:ℂ)⁻¹*(-w r 0+f r 0)) r:=hasDerivAt_pi.mp (B.velocity r er) 0
    rw [j.deriv];field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans er).ne'] <;> ring
  refine ⟨HH,?_⟩
  apply (show Tendsto (fun r : ℝ=>(r:ℂ)*f r 2-((r:ℂ)^2*deriv (fun u=>w u 0) r)/2) atTop (𝓝 (h/2)) by
    simpa only [zero_sub,neg_div,neg_neg] using F2.sub (HH.div_const 2)).congr'
  filter_upwards [eventually_gt_atTop R] with r er
  have C:=hasDerivAt_pi.mp (W r er) 2;have H:=hasDerivAt_pi.mp (W r er) 0
  have j1:=C.fun_add (H.div_const 2)
  have j2:HasDerivAt (fun r=>w r 2+w r 0/2) ((r:ℂ)⁻¹*(0+f r 2)) r:=hasDerivAt_pi.mp (B.velocity r er) 2
  have row:=j1.unique j2
  rw [C.deriv,H.deriv];rw [zero_add] at row
  field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans er).ne'] at row
  linear_combination (norm:=ring) -(r:ℂ)*row/2

theorem time_slope_derivative_limit {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    (P : ∀r,R<r → DifferentiableAt ℝ φ r) (PP : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r) :
    Tendsto (fun r : ℝ=>r^2*deriv (timeSlope D S) r) atTop (𝓝 (-2)) := by
  have i:Tendsto (fun r : ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have ds:Tendsto (fun r : ℝ=>D r/S r) atTop (𝓝 0):=by
    apply (show Tendsto (fun r : ℝ=>(D r/(S r/r^2))*r⁻¹*r⁻¹) atTop (𝓝 0) by
      simpa only [Pi.div_def,div_one,mul_zero] using ((F.lapse.div F.speed one_ne_zero).mul i).mul i).congr'
    filter_upwards [eventually_gt_atTop R] with r e;field_simp [(A.radius.trans e).ne',(A.speed r e).ne']
  have rf:Tendsto (fun r : ℝ=>r*timeSlope D S r) atTop (𝓝 2):=by
    apply (show Tendsto (fun r : ℝ=>(qOrbitSlope D S r/r)/(S r/r^2)) atTop (𝓝 2) by
      simpa only [Pi.div_def,div_one] using F.redshift.div F.speed one_ne_zero).congr'
    filter_upwards [eventually_gt_atTop R] with r e;unfold timeSlope;field_simp [(A.radius.trans e).ne',(A.speed r e).ne'] <;> ring
  have j:=(((ds.add_const 1).const_mul 2).sub ((F.normal.pow 2).const_mul (2*γ))).sub (rf.mul (rf.sub (geometry_log_normals A F).1))
  apply (show Tendsto (fun r : ℝ=>2*(D r/S r+1)-2*γ*(r*deriv φ r)^2-(r*timeSlope D S r)*(r*timeSlope D S r-r*(deriv D r/D r))) atTop (𝓝 (-2)) by
    convert j using 1 <;> norm_num).congr'
  filter_upwards [eventually_gt_atTop R] with r e
  rw [(time_slope_jet A e (P r e) (PP r e)).deriv]
  field_simp [(A.radius.trans e).ne',(A.speed r e).ne',(A.lapse r e).ne'] <;> ring

#print axioms metric_derivative_readout
end AdS4CFT3.Scalar.Thermal.Polar.UV

