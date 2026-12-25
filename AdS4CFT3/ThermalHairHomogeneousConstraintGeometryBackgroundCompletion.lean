import AdS4CFT3.ThermalHairPolarDynamicConstraintPropagation
import AdS4CFT3.ThermalHairPolarDynamicMomentumJets

/-!
# Exact physical constraint geometry supplies the flux background identities

The genuine first radial Einstein–KG geometry jets
imply all three conserved-form background derivative
rows used in the current polar symplectic analysis:
enthalpy, scalar momentum, and redshift. This completes
the common algebraic-to-differential interface for any
original physical background, including the legacy
real family just transported to the actual geometry.
No extra radial identity is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

theorem constraint_geometry_enthalpy_row
    {R:ℝ} {γ:ℂ} {d s Z p b M:ℝ→ℂ}
    (G:ConstraintGeometry R d s Z p b M γ) {r:ℝ} (hr:R<r):
    HasDerivAt (fun x:ℝ=>(x:ℂ)^2*Z x/2-(x:ℂ)*s x) (d r) r:=by
  have I:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  apply ((((I.fun_pow 2).fun_mul (G.redshift r hr)).div_const 2).fun_sub (I.fun_mul (G.speed r hr))).congr_deriv
  unfold redshiftJet speedJet
  field_simp [Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne'] <;> ring

theorem constraint_geometry_scalar_momentum_row
    {R:ℝ} {γ:ℂ} {d s Z p b M:ℝ→ℂ}
    (G:ConstraintGeometry R d s Z p b M γ) {r:ℝ} (hr:R<r):
    HasDerivAt (fun x:ℝ=>(x:ℂ)^2*s x*p x) ((r:ℂ)^2*d r*b r) r:=by
  have I:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  apply (((I.fun_pow 2).fun_mul (G.speed r hr)).fun_mul (G.gradient r hr)).congr_deriv
  unfold speedJet scalarGradientJet
  field_simp [Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne',G.nonzeroSpeed r hr] <;> ring

theorem constraint_geometry_redshift_row
    {R:ℝ} {γ:ℂ} {d s Z p b M:ℝ→ℂ}
    (G:ConstraintGeometry R d s Z p b M γ) {r:ℝ} (hr:R<r):
    HasDerivAt (fun x=>d x*s x) (d r*Z r) r:=by
  apply ((G.lapse r hr).fun_mul (G.speed r hr)).congr_deriv
  unfold lapseJet speedJet
  ring

theorem ConstraintGeometry.background_rows
    {R:ℝ} {γ:ℂ} {d s Z p b M:ℝ→ℂ}
    (G:ConstraintGeometry R d s Z p b M γ):
    Background R d s Z p b:=
  ⟨G.radius,G.nonzeroSpeed,fun r hr=>constraint_geometry_enthalpy_row G hr,
    fun r hr=>constraint_geometry_scalar_momentum_row G hr,fun r hr=>constraint_geometry_redshift_row G hr⟩

theorem ConstraintGeometry.smooth_rows
    {R:ℝ} {γ:ℂ} {d s Z p b M:ℝ→ℂ}
    (G:ConstraintGeometry R d s Z p b M γ):
    SmoothBackground R d s Z p b:=
  ⟨fun r hr=>(G.lapse r hr).differentiableAt,fun r hr=>(G.speed r hr).differentiableAt,
    fun r hr=>(G.redshift r hr).differentiableAt,fun r hr=>(G.gradient r hr).differentiableAt,
    fun r hr=>(G.force r hr).differentiableAt⟩

#print axioms ConstraintGeometry.background_rows
#print axioms ConstraintGeometry.smooth_rows
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
