import AdS4CFT3.ThermalHairPolarDynamicOriginalDrivenImaginaryUV
import AdS4CFT3.ThermalHairPolarDynamicRobinCutoff

/-!
# True mixed-Robin imaginary canonical UV endpoint

The gravitational momentum and scalar normal error limits
already control arbitrary complex frequencies. Here the
full complex BF Robin pair, not merely its real part,
is used to establish the self-adjoint imaginary end
condition for the frequency-affine physical pencil.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set Complex ComplexConjugate Real
open scoped Topology

theorem original_Robin_imaginary_uv_zero {g l μ κ a:ℝ} {x:ℝ → Coordinates} {u:ℝ→Quad}
    {α X0 C0 z:ℂ} (gn:g≠0) (ln:l≠0) (l2:l+2≠0) (mp:0<μ)
    (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (rho:∀ᶠ r in atTop,x r 5=(r⁻¹)^2)
    (bg:Tendsto (fun r=>r^(3/8:ℝ)*(x r 3)) atTop (𝓝 0))
    (src:Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (u r)-
      (Real.log (r/μ):ℂ)*α) atTop (𝓝 ((κ:ℂ)*α)))
    (normal:Tendsto (fun r=>(Real.log (r/μ):ℂ)*
      (rawBFNormal (fromCoordinates g l (x r)) r (u r)-α)) atTop (𝓝 0))
    (geom:Tendsto (fun r=>(u r).grav) atTop (𝓝 X0))
    (area:Tendsto (fun r:ℝ=>(r:ℂ)*(u r).area) atTop (𝓝 C0)):
    Tendsto (fun r=>imaginaryEnergy (originalRobinCanonical (fromCoordinates g l (x r)) r z (u r)))
      atTop (𝓝 0):=original_robin_imaginary_uv_limit gn ln l2 mp X rho bg src normal geom area

#print axioms original_Robin_imaginary_uv_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
