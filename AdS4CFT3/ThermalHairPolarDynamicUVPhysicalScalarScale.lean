import AdS4CFT3.ThermalHairPolarDynamicUVPhysicalPotentialScale
import AdS4CFT3.ThermalHairPolarDynamicExplicitScalarPotential

/-!
# Original scalar configuration column velocities in compact coordinates
Both raw metric area and scalar normal readouts are retained.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Complex

theorem scalar_original_lapse_scaled (r:ℝ) (q:Data) (rn:r≠0)
    (fn:q.F≠0) (tn:T q≠0) (h:q.rho=(r⁻¹)^2):
    let u:=scalarColumnQuad r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam
    lapseRead r q.d (originalS r q) (originalZ r q) (originalP r q) (originalB r q)
      q.gamma q.lam 0 u=(r:ℂ)*(Hunit q:ℂ):=by
  obtain ⟨x,w,C,P⟩:=original_scalar_column_scaled r q rn tn h
  change lapseRead _ _ _ _ _ _ _ _ 0 (scalarColumnQuad _ _ _ _ _ _ _ _)=_
  unfold scalarColumnQuad at *
  unfold lapseRead Hunit Vunit
  rw [x,w,C,P,original_hc r q rn fn tn h,original_hv_scaled r q rn tn h,
    original_hp_scaled r q rn tn]
  dsimp [originalP]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring

theorem scalar_original_velocities_scaled (r:ℝ) (q:Data) (rn:r≠0)
    (fn:q.F≠0) (tn:T q≠0) (h:q.rho=(r⁻¹)^2):
    let u:=scalarColumnQuad r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam
    scalarAreaBase r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam u=(areaVel q:ℂ) ∧
    scalarNormalBase r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.mass q.gamma q.lam u=(r:ℂ)^2*(normalVel q:ℂ):=by
  have j:=scalar_original_lapse_scaled r q rn fn tn h
  obtain ⟨x,w,C,P⟩:=original_scalar_column_scaled r q rn tn h
  dsimp only [scalarColumnQuad] at j ⊢
  unfold scalarAreaBase scalarNormalBase
  rw [j,w,C]
  unfold areaVel normalVel Vunit qforce
  rw [h]
  dsimp [originalS,originalZ,originalP,originalB,E]
  push_cast
  refine ⟨?_,?_⟩ <;> field_simp [Complex.ofReal_ne_zero.mpr rn,
    Complex.ofReal_ne_zero.mpr fn] <;> ring

#print axioms scalar_original_velocities_scaled
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
