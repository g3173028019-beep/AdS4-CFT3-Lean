import AdS4CFT3.ThermalHairPolarDynamicUVFramePhysicalScale
import AdS4CFT3.ThermalHairPolarDynamicExplicitCoordinateDrift

/-!
# The original zero-spectral potential and coordinate drift at the UV scale

These are the exact rescalings of the archived physical reference
columns with their true Darboux forms. The scalar column includes
the physical lapse perturbation and its raw normal derivative,
rather than retaining only the minimally coupled probe mass.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Complex

theorem original_kinetic_scaled (r:ℝ) (q:Data) (rn:r≠0)
    (dn:q.d≠0) (fn:q.F≠0) (gn:q.gamma≠0) (ln:q.lam≠0)
    (l2:q.lam+2≠0) (h:q.rho=(r⁻¹)^2):
    k11 r q.d (originalS r q) (originalZ r q) q.lam=(K11 q:ℂ)/(r:ℂ)^2 ∧
    k12 r q.d (originalS r q) (originalZ r q) (originalP r q) q.lam=(K12 q:ℂ)/(r:ℂ)^4 ∧
    k22 r (originalS r q) (originalP r q) q.gamma q.lam=(K22 q:ℂ)/(r:ℂ)^4:=by
  have rc:=Complex.ofReal_ne_zero.mpr rn
  have dc:=Complex.ofReal_ne_zero.mpr dn
  have fc:=Complex.ofReal_ne_zero.mpr fn
  have gc:=Complex.ofReal_ne_zero.mpr gn
  have lc:=Complex.ofReal_ne_zero.mpr ln
  have l2c:(q.lam:ℂ)+2≠0:=by exact_mod_cast l2
  unfold k11 k12 k22 K11 K12 K22
  rw [original_ell r q rn,h]
  dsimp [originalS,originalP]
  push_cast
  refine ⟨?_,?_,?_⟩ <;> field_simp [rc,dc,fc,gc,lc,l2c] <;> ring

theorem original_grav_area_scaled (r:ℝ) (q:Data) (rn:r≠0)
    (fn:q.F≠0) (tn:T q≠0) (h:q.rho=(r⁻¹)^2):
    gravAreaBase r q.d (originalS r q) (originalZ r q) (originalP r q)
      q.gamma q.lam=(gravArea q:ℂ)/(r:ℂ)^2:=by
  unfold gravAreaBase gravArea
  rw [original_total r q rn,h]
  dsimp [originalS,originalP]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn,Complex.ofReal_ne_zero.mpr fn,
    Complex.ofReal_ne_zero.mpr tn] <;> ring

theorem original_grav_normal (r:ℝ) (q:Data) (rn:r≠0)
    (fn:q.F≠0) (tn:T q≠0) (h:q.rho=(r⁻¹)^2):
    gravNormalBase r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam=(gravNormal q:ℂ):=by
  unfold gravNormalBase gravNormal qforce
  rw [original_total r q rn,h]
  dsimp [originalS,originalP,originalZ,originalB]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn,Complex.ofReal_ne_zero.mpr fn,
    Complex.ofReal_ne_zero.mpr tn] <;> ring

theorem original_grav_potential_scaled (r:ℝ) (q:Data) (rn:r≠0)
    (fn:q.F≠0) (tn:T q≠0) (h:q.rho=(r⁻¹)^2):
    gravPotentialBase r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam=(baseV11normalized q:ℂ)/(r:ℂ)^2 ∧
    mixedPotentialBase r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam=(baseV12 q:ℂ):=by
  unfold gravPotentialBase mixedPotentialBase baseV11normalized baseV12
  rw [original_grav_area_scaled r q rn fn tn h,original_grav_normal r q rn fn tn h,
    original_formK r q rn,original_formD_scaled r q rn h tn]
  unfold formC
  rw [original_total r q rn]
  dsimp [originalP]
  push_cast
  refine ⟨?_,?_⟩ <;> field_simp [Complex.ofReal_ne_zero.mpr rn,
    Complex.ofReal_ne_zero.mpr tn] <;> ring

theorem original_drifts_scaled (r:ℝ) (q:Data) (rn:r≠0)
    (dn:q.d≠0) (fn:q.F≠0) (gn:q.gamma≠0) (ln:q.lam≠0)
    (l2:q.lam+2≠0) (tn:T q≠0) (h:q.rho=(r⁻¹)^2):
    gravDrift11 r q.d (originalS r q) (originalP r q) q.gamma q.lam=(drift11 q:ℂ)/(r:ℂ)^3 ∧
    gravDrift12 r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam=(drift12 q:ℂ)/(r:ℂ) ∧
    scalarDrift21 r q.d (originalS r q) (originalZ r q) (originalP r q)
      q.gamma q.lam=(drift21 q:ℂ)/(r:ℂ)^3 ∧
    scalarDrift22 r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam=(drift22 q:ℂ)/(r:ℂ):=by
  obtain ⟨k1,k2,k3⟩:=original_kinetic_scaled r q rn dn fn gn ln l2 h
  unfold gravDrift11 gravDrift12 scalarDrift21 scalarDrift22
  rw [k1,k2,original_grav_area_scaled r q rn fn tn h,
    original_formB_zero r q rn h,original_hv_scaled r q rn tn h]
  unfold drift11 drift12 drift21 drift22
  rw [h]
  dsimp [originalS,originalP]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [Complex.ofReal_ne_zero.mpr rn,
    Complex.ofReal_ne_zero.mpr fn] <;> ring

#print axioms original_grav_potential_scaled
#print axioms original_drifts_scaled
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
