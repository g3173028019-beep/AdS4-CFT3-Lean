import AdS4CFT3.ThermalHairHomogeneousStaticFamilyMixedDerivatives

/-!
# Actual mixed jet transport for lapse, blackening and scalar tangent fields

For a joint C² family, the one-dimensional parameter
derivative of a radial derivative is the radial
derivative of the actual parameter tangent. If that
parameter tangent is known locally to be a field w,
the required mixed derivative has coefficient w'.
In particular the physical lapse variation is D ρ,
so its mixed derivative is D'ρ+Dρ'. This discharges
the corresponding analytic jet input of the actual
static Einstein–KG family tangent directly from
ordinary joint C² regularity. The identical argument
applies to the true KG momentum if that family
momentum is joint C² (e.g. a sufficiently smooth
original scalar family).
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

theorem actual_mixed_radial_parameter_jet
    {Φ:ℝ×ℝ→ℂ} {t r:ℝ} (H:ContDiffAt ℝ 2 Φ (t,r))
    {v:ℝ→ℂ} (D:DifferentiableAt ℝ v r)
    (E:∀ᶠ y in 𝓝 r,deriv (fun x=>Φ (x,y)) t=v y):
    HasDerivAt (fun x=>deriv (fun y=>Φ (x,y)) r) (deriv v r) t:=by
  have A:=family_parameter_of_radial_partial H
  have B:=family_radial_of_parameter_partial H
  have V:HasDerivAt (fun x=>deriv (fun y=>Φ (y,x)) t) (deriv v r) r:=
    D.hasDerivAt.congr_of_eventuallyEq E
  have e:=B.unique V
  apply A.congr_deriv
  have s:=H.isSymmSndFDerivAt (by simp) (1,0) (0,1)
  exact s.trans e

theorem actual_mixed_lapse_normalized_parameter_jet
    {Φ:ℝ×ℝ→ℂ} {t r:ℝ} (H:ContDiffAt ℝ 2 Φ (t,r))
    {D ρ:ℝ→ℂ} (Dd:DifferentiableAt ℝ D r) (Rd:DifferentiableAt ℝ ρ r)
    (E:∀ᶠ y in 𝓝 r,deriv (fun x=>Φ (x,y)) t=D y*ρ y):
    HasDerivAt (fun x=>deriv (fun y=>Φ (x,y)) r) (deriv D r*ρ r+D r*deriv ρ r) t:=by
  have J:=Dd.hasDerivAt.fun_mul Rd.hasDerivAt
  exact (actual_mixed_radial_parameter_jet H J.differentiableAt E).congr_deriv J.deriv

theorem actual_mixed_scalar_gradient_parameter_jet
    {Φ:ℝ×ℝ→ℂ} {t r:ℝ} (H:ContDiffAt ℝ 2 Φ (t,r))
    {v:ℝ→ℂ} (D:DifferentiableAt ℝ v r)
    (E:∀ᶠ y in 𝓝 r,deriv (fun x=>Φ (x,y)) t=v y):
    HasDerivAt (fun x=>deriv (fun y=>Φ (x,y)) r) (deriv v r) t:=
  actual_mixed_radial_parameter_jet H D E

#print axioms actual_mixed_lapse_normalized_parameter_jet
#print axioms actual_mixed_scalar_gradient_parameter_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
