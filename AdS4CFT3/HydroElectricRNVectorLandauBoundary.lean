import AdS4CFT3.HydroElectricRNVectorPhysicalUnits
/-!
# Source, charge response and Landau frame at the actual AdS boundary

Rescale both short integration intervals to [0,1]. This proves
r b(r) → −D and r³ j(r) → 0 at the true noncompact boundary, rather
than just prescribing zero Dirichlet data in a compact chart. Thus the
bulk vector carries a normalizable electric response but no independent
normalizable momentum boost in the boundary stress.
-/
noncomputable section
set_option maxHeartbeats 265000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Physical

def primitiveMean (a u:ℝ):ℝ:=∫t in (0:ℝ)..1,clamped a (u*t)
def dragMean (a u:ℝ):ℝ:=∫t in (0:ℝ)..1,t^2*A a (u*t)

theorem means_continuous {a:ℝ} (an:0≤a) (hot:a<3):
    Continuous (primitiveMean a) ∧ Continuous (dragMean a) := by
  have C:=clamped_continuous an hot
  have D:=gauge_continuous an hot
  constructor
  · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact C.comp (continuous_fst.mul continuous_snd)
  · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (continuous_snd.pow 2).mul (D.comp (continuous_fst.mul continuous_snd))

theorem means_zero (a:ℝ):
    primitiveMean a 0=absorption a ∧ dragMean a 0=0 := by
  simp [primitiveMean,dragMean,clamped,Tensor.clip,kernel,Tensor.regularizer,Z,source,absorption]

theorem mean_identities (a u:ℝ) :
    primitive a u=u*primitiveMean a u ∧ drag a u=u^3*dragMean a u := by
  constructor
  · have E:=intervalIntegral.smul_integral_comp_mul_left (f:=clamped a) (a:=(0:ℝ)) (b:=1) u
    simpa only [smul_eq_mul,mul_zero,mul_one,primitive,primitiveMean] using E.symm
  · have E:=intervalIntegral.smul_integral_comp_mul_left (f:=fun t:ℝ=>t^2*A a t) (a:=(0:ℝ)) (b:=1) u
    simp only [smul_eq_mul,mul_zero,mul_one] at E
    calc drag a u=u*∫t in (0:ℝ)..1,(u*t)^2*A a (u*t):=E.symm
         _=u*∫t in (0:ℝ)..1,u^2*(t^2*A a (u*t)):=by congr 1;apply intervalIntegral.integral_congr;intro t _;ring
         _=u^3*dragMean a u:=by rw [intervalIntegral.integral_const_mul];unfold dragMean;ring

theorem toward_boundary (h:ℝ):Tendsto (fun r:ℝ=>h/r) atTop (𝓝 0):=by
  simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul h

theorem source_limits {q h:ℝ} (hot:q^2<3):
    Tendsto (b q h) atTop (𝓝 0) ∧ Tendsto (j q h) atTop (𝓝 0) := by
  have T:=toward_boundary h
  have G:ContinuousAt (A (q^2)) 0:=(gauge_continuous (sq_nonneg q) hot).continuousAt
  have J:ContinuousAt (drag (q^2)) 0:=(shift_derivative (sq_nonneg q) hot 0).continuousAt
  constructor
  · change Tendsto (fun r:ℝ=>A (q^2) (h/r)/h^2) atTop (𝓝 0)
    simpa [Function.comp_def] using ((G.tendsto.comp T).div_const (h^2))
  · change Tendsto (fun r:ℝ=>2*q/h^3*drag (q^2) (h/r)) atTop (𝓝 0)
    simpa [drag,Function.comp_def] using (J.tendsto.comp T).const_mul (2*q/h^3)

theorem response_and_landau {q h:ℝ} (hp:0<h) (hot:q^2<3) :
    Tendsto (fun r:ℝ=>r*b q h r) atTop (𝓝 (-(diffusion q h))) ∧
    Tendsto (fun r:ℝ=>r^3*j q h r) atTop (𝓝 0) := by
  have T:=toward_boundary h
  have M:=means_continuous (sq_nonneg q) hot
  have z:Continuous (Z (q^2)):=by unfold Z;fun_prop
  have G: Tendsto (fun r:ℝ=> -Z (q^2) (h/r)*primitiveMean (q^2) (h/r)/h)
      atTop (𝓝 (-diffusion q h)):=by
    have T₁: Tendsto (fun r:ℝ=>Z (q^2) (h/r)) atTop (𝓝 (Z (q^2) 0)):=z.continuousAt.tendsto.comp T
    have T₂: Tendsto (fun r:ℝ=>primitiveMean (q^2) (h/r)) atTop (𝓝 (primitiveMean (q^2) 0)):=M.1.continuousAt.tendsto.comp T
    simpa [Z,(means_zero (q^2)).1,diffusion,neg_div] using ((T₁.neg.mul T₂).div_const h)
  have J: Tendsto (fun r:ℝ=>2*q*dragMean (q^2) (h/r)) atTop (𝓝 0):=by
    have T₁:Tendsto (fun r:ℝ=>dragMean (q^2) (h/r)) atTop (𝓝 (dragMean (q^2) 0)):=M.2.continuousAt.tendsto.comp T
    simpa [(means_zero (q^2)).2] using T₁.const_mul (2*q)
  constructor
  · apply G.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    unfold b A;rw [(mean_identities (q^2) (h/r)).1];field_simp [hp.ne',rp.ne'] <;> ring
  · apply J.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    unfold j;rw [(mean_identities (q^2) (h/r)).2];field_simp [hp.ne',rp.ne'] <;> ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Physical
