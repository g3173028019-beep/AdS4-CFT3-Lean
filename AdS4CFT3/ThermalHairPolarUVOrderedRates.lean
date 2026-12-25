import AdS4CFT3.ThermalHairPolarUVIndicial
import AdS4CFT3.ThermalHairPolarUVGeometryRate

/-!
# Weighted coefficient limits for the original hairy saddle

A log-BF condensate and its lapse backreaction drop out at first inverse
radius in the normalized Euler coefficients. The compact curvature term
in F is exactly −1. The radial slope estimate uses the nonlinear
Einstein angular equation and has the same gain as the lapse and speed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Real Filter
open scoped Topology

structure Rates (D S φ : ℝ→ℝ) : Prop where
  lapse : Tendsto D atTop (𝓝 1)
  speed : Tendsto (fun r=>S r/r^2) atTop (𝓝 1)
  redshift : Tendsto (fun r=>qOrbitSlope D S r/r) atTop (𝓝 2)
  scalar : Tendsto φ atTop (𝓝 0)
  normal : Tendsto (fun r=>r*deriv φ r) atTop (𝓝 0)
  lapseFast : Tendsto (fun r=>r*(D r-1)) atTop (𝓝 0)
  speedFast : Tendsto (fun r=>r*(S r/r^2-1)) atTop (𝓝 0)
  redshiftFast : Tendsto (fun r=>r*(qOrbitSlope D S r/r-2)) atTop (𝓝 0)
  scalarFast : Tendsto (fun r=>r*φ r) atTop (𝓝 0)
  normalFast : Tendsto (fun r=>r*(r*deriv φ r)) atTop (𝓝 0)

theorem original_rates {g γ R : ℝ} {M χ φ : ℝ→ℝ} (A : QArealExterior g γ R M χ φ)
    {v : QBFTrace} (B : QBFScalarTraceAt 1 φ v) (L : Tendsto χ atTop (𝓝 0))
    (K : Tendsto (fun r=>qAF M r-r^2) atTop (𝓝 (-1))) :
    let D:=fun r=>Real.exp (-(χ r));let S:=qArealSpeed D (qAF M)
    Rates D S φ := by
  let D:=fun r=>Real.exp (-(χ r));let S:=qArealSpeed D (qAF M)
  have E:=qPolarBackData_of_areal A
  have f:=B.field_vanish zero_lt_one;have b:=B.slopefield_vanish zero_lt_one
  obtain ⟨fr,b'r⟩:=bf_power_improvement zero_lt_one B
  have br:Tendsto (fun r=>r*(r*deriv φ r)) atTop (𝓝 0):=b'r.congr' (Eventually.of_forall (by intro r; ring))
  have z:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have D0:Tendsto D atTop (𝓝 1):=by simpa [D,Function.comp_def] using (Real.continuous_exp.tendsto (0:ℝ)).comp L.neg
  have DC:=bf_areal_lapse_falloff A zero_lt_one B L
  have ex:=(qExpR_smooth.continuous.tendsto 0).comp L.neg
  have D1:Tendsto (fun r=>r*(D r-1)) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=> -(χ r*r)*qExpR (-(χ r))) atTop (𝓝 0) by simpa only [neg_zero,zero_mul,Function.comp_def] using DC.neg.mul ex).congr'
    filter_upwards with r;dsimp [D];rw [←qExpR_exact];ring
  have F1:=K.mul z
  have S1:Tendsto (fun r=>r*(S r/r^2-1)) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>r*(D r-1)+D r*((qAF M r-r^2)*r⁻¹)) atTop (𝓝 0) by
      simpa only [mul_zero,zero_add,add_zero] using D1.add (D0.mul F1)).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r n;dsimp [S,qArealSpeed];field_simp [n] <;> ring
  have S0:Tendsto (fun r=>S r/r^2) atTop (𝓝 1):=by
    apply (show Tendsto (fun r=>r*(S r/r^2-1)*r⁻¹+1) atTop (𝓝 1) by simpa using (S1.mul z).add_const 1).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r n;field_simp [n] <;> ring
  have V1:Tendsto (fun r=>r*qPotential g (φ r)) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(-(9/8):ℝ)*(r*φ r)*φ r+(g/4)*(r*φ r)*(φ r)^3) atTop (𝓝 0) by
      simpa using ((fr.const_mul (-(9/8):ℝ)).mul f).add ((fr.const_mul (g/4)).mul (f.pow 3))).congr'
    filter_upwards with r;unfold qPotential;ring
  have Z1:Tendsto (fun r=>r*(qOrbitSlope D S r/r-2)) atTop (𝓝 0):=by
    have h:=((((D1.const_mul 3).sub S1).sub ((D0.const_mul (2*γ)).mul V1)).sub (D0.mul z)).add
      (((S0.const_mul γ).mul br).mul b)
    apply (show Tendsto (fun r=>3*(r*(D r-1))-r*(S r/r^2-1)-2*γ*D r*(r*qPotential g (φ r))-D r*r⁻¹+
      γ*(S r/r^2)*(r*(r*deriv φ r))*qBFHairSlope φ r) atTop (𝓝 0) by simpa using h).congr'
    filter_upwards [eventually_gt_atTop R] with r e
    rw [scaled_redshift E e];unfold qPolarMultiplier qBFHairSlope;field_simp [(A.radius.trans e).ne'] <;> ring
  exact ⟨D0,S0,redshift_uv E D0 S0 zero_lt_one B,f,b,D1,S1,Z1,fr,br⟩

end AdS4CFT3.Scalar.Thermal.Polar.UV
namespace AdS4CFT3.Scalar.Thermal
open Set Filter Polar.UV
open scoped Topology

theorem actual_ordered_polar_UV_rates (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let D:=qThermalHessianD g γ a;let F:=qThermalHessianF g γ a;let Φ:=qThermalHessianPhi g γ a
    Tendsto (fun r=>F r-r^2) atTop (𝓝 (-1)) ∧ Rates D (qArealSpeed D F) Φ := by
  filter_upwards [qThermal_path g γ] with a path
  obtain ⟨Y,T⟩:=path.1.eqn.self_of_nhds
  have K:=relative_curvature_offset path.1.radius g γ a (qTC g γ a) Y T
  dsimp only at K ⊢
  rw [T] at K
  have B:=qRaw_pull_BF path.1.radius zero_lt_one a ((qTY g γ a).1)
  obtain ⟨L,_⟩:=qHairPath_uvGeometry path.1 zero_lt_one
  exact ⟨K,original_rates path.2.self_of_nhds B L K⟩

#print axioms actual_ordered_polar_UV_rates
end AdS4CFT3.Scalar.Thermal
