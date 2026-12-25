import AdS4CFT3.ThermalHairPolarFluxGeometricInputs
import Mathlib.Analysis.Calculus.LHopital

/-!
# Horizon KG relation from the physical background flux

Neither boundedness of φ″ nor a Frobenius series is used. At a simple
horizon, the derivative of the areal KG momentum is the force density,
and the derivative of its vanishing weight has a nonzero limit. Their
quotient yields the actual one-sided scalar gradient relation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter Complex
open scoped Topology

theorem tip_KG_from_areal_flux {R k D p₀ b₀ : ℝ} {d s p b : ℝ→ℝ}
    (rp : 0<R) (kp : 0<k) (sp : ∀r,R<r → 0<s r)
    (ss : ∀r,R<r → DifferentiableAt ℝ s r)
    (kg : ∀r,R<r → HasDerivAt (fun r : ℝ=>r^2*s r*p r) (r^2*d r*b r) r)
    (hz : Tendsto s (𝓝[>]R) (𝓝 0)) (hk : Tendsto (deriv s) (𝓝[>]R) (𝓝 k))
    (hd : Tendsto d (𝓝[>]R) (𝓝 D)) (hv : Tendsto p (𝓝[>]R) (𝓝 p₀))
    (hb : Tendsto b (𝓝[>]R) (𝓝 b₀)) : k*p₀=D*b₀ := by
  let W:=fun r : ℝ=>r^2*s r;let W₁:=fun r : ℝ=>2*r*s r+r^2*deriv s r
  let F:=fun r : ℝ=>r^2*d r*b r
  have J:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have wz:Tendsto W (𝓝[>]R) (𝓝 0):=by simpa [W] using (J.pow 2).mul hz
  have wd:Tendsto W₁ (𝓝[>]R) (𝓝 (R^2*k)):=by
    simpa [W₁] using (((J.const_mul 2).mul hz).add ((J.pow 2).mul hk))
  have wn:R^2*k≠0:=mul_ne_zero (pow_ne_zero 2 rp.ne') kp.ne'
  have wf:Tendsto F (𝓝[>]R) (𝓝 (R^2*D*b₀)):=((J.pow 2).mul hd).mul hb
  have wj:∀ᶠ r in 𝓝[>]R,HasDerivAt W (W₁ r) r:=by
    filter_upwards [self_mem_nhdsWithin] with r e
    apply (((hasDerivAt_id' r).fun_pow 2).fun_mul (ss r e).hasDerivAt).congr_deriv
    dsimp [W₁];ring
  have yj:∀ᶠ r in 𝓝[>]R,HasDerivAt (fun t=>W t*p t) (F r) r:=by
    filter_upwards [self_mem_nhdsWithin] with r e using kg r e
  have l:=HasDerivAt.lhopital_zero_nhdsGT yj wj (wd.eventually_ne wn)
    (show Tendsto (fun r=>W r*p r) (𝓝[>]R) (𝓝 0) by simpa using wz.mul hv) wz (wf.div wd wn)
  have lc:Tendsto p (𝓝[>]R) (𝓝 ((R^2*D*b₀)/(R^2*k))):=by
    apply l.congr';filter_upwards [self_mem_nhdsWithin] with r e
    have nw:W r≠0:=mul_ne_zero (pow_ne_zero _ (rp.trans e).ne') (sp r e).ne'
    field_simp [nw]
  have eq:=(eq_div_iff wn).mp (tendsto_nhds_unique hv lc)
  apply mul_left_cancel₀ (pow_ne_zero 2 rp.ne')
  linear_combination (norm:=ring) eq

theorem get_horizon_geometry {R k D p₀ b₀ : ℝ} {d s Z p b : ℝ→ℝ}
    (rp : 0<R) (kp : 0<k) (sp : ∀r,R<r → 0<s r)
    (ss : ∀r,R<r → DifferentiableAt ℝ s r)
    (kg : ∀r,R<r → HasDerivAt (fun r : ℝ=>r^2*s r*p r) (r^2*d r*b r) r)
    (hz : Tendsto s (𝓝[>]R) (𝓝 0)) (hk : Tendsto (deriv s) (𝓝[>]R) (𝓝 k))
    (hZ : Tendsto Z (𝓝[>]R) (𝓝 k)) (hd : Tendsto d (𝓝[>]R) (𝓝 D))
    (hv : Tendsto p (𝓝[>]R) (𝓝 p₀)) (hb : Tendsto b (𝓝[>]R) (𝓝 b₀)) :
    HorizonGeometry R (reField d) (reField s) (reField Z) (reField p) (reField b) D k p₀ b₀ :=
  geometry_of_real_limits hd hz hZ hv hb (tip_KG_from_areal_flux rp kp sp ss kg hz hk hd hv hb)

#print axioms get_horizon_geometry
end AdS4CFT3.Scalar.Thermal.Polar.Flux
