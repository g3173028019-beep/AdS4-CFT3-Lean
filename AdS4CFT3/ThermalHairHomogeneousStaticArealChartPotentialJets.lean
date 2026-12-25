import AdS4CFT3.ThermalHairHomogeneousStaticArealChartMomentumJet

/-!
# Standard scalar-potential composition supplies the final physical family jets

The original trace-reversed angular matter multiplier
is U=−3+2γ V(φ), and the scalar source is V′(φ).
For the actual scalar potential and its first two
derivatives, the ordinary chain rule supplies the
parameter jets 2γ V′(φ)δφ and V″(φ)δφ. Combined
with the genuine joint C² geometric/field/momentum
chart, the entire true original static family tangent
now follows from nonlinear field equations and
ordinary analytic regularity. The potential functions
are supplied, not replaced by an assumed perturbative
mass or a new invented potential.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

namespace StaticArealFamily
variable {R t:ℝ} {γ K:ℂ} (A:StaticArealFamily R t γ K)

structure PotentialFamilyModel (V B M:ℂ→ℂ):Prop where
  potential : ∀r>R,∀ᶠ x in 𝓝 t,A.potential x r= -3+2*γ*V (A.scalar x r)
  force : ∀r>R,∀ᶠ x in 𝓝 t,A.force x r=B (A.scalar x r)
  massAtBackground : ∀r>R,A.M r=M (A.scalar t r)
  potentialDerivative : ∀r>R,HasDerivAt V (B (A.scalar t r)) (A.scalar t r)
  forceDerivative : ∀r>R,HasDerivAt B (M (A.scalar t r)) (A.scalar t r)

theorem PotentialFamilyModel.actual_force_jet {V B M:ℂ→ℂ} (P:A.PotentialFamilyModel V B M)
    {r:ℝ} (hr:R<r) (S:HasDerivAt (fun x=>A.scalar x r) (A.fixedParamScalar r) t):
    HasDerivAt (fun x=>A.force x r) (A.M r*A.fixedParamScalar r) t:=by
  have H:=(P.forceDerivative r hr).scomp t S
  have E:=H.congr_of_eventuallyEq (P.force r hr)
  rw [P.massAtBackground r hr]
  apply E.congr_deriv
  simp [smul_eq_mul]
  ring

theorem PotentialFamilyModel.actual_potential_jet {V B M:ℂ→ℂ} (P:A.PotentialFamilyModel V B M)
    {r:ℝ} (hr:R<r) (S:HasDerivAt (fun x=>A.scalar x r) (A.fixedParamScalar r) t):
    HasDerivAt (fun x=>A.potential x r) (2*γ*A.b r*A.fixedParamScalar r) t:=by
  have H:=(P.potentialDerivative r hr).scomp t S
  have E:=((H.const_mul (2*γ)).const_add (-3)).congr_of_eventuallyEq (P.potential r hr)
  have h:A.b r=B (A.scalar t r):=(P.force r hr).self_of_nhds
  rw [h]
  apply E.congr_deriv
  simp [smul_eq_mul]
  ring

theorem actual_regular_chart_from_potential
    {V B M:ℂ→ℂ} (P:A.PotentialFamilyModel V B M)
    (D:∀r>R,ContDiffAt ℝ 2 (fun z:ℝ×ℝ=>A.lapse z.1 z.2) (t,r))
    (F:∀r>R,ContDiffAt ℝ 2 (fun z:ℝ×ℝ=>A.blackening z.1 z.2) (t,r))
    (S:∀r>R,ContDiffAt ℝ 2 (fun z:ℝ×ℝ=>A.scalar z.1 z.2) (t,r))
    (Q:∀r>R,ContDiffAt ℝ 2 A.trueKGMomentumFamily (t,r)):
    A.JointRegularChart:=by
  refine ⟨D,F,S,Q,?_,?_⟩
  · intro r hr
    exact P.actual_potential_jet A hr (actual_chart_parameter_jet ((S r hr).differentiableAt (by norm_num)))
  · intro r hr
    exact P.actual_force_jet A hr (actual_chart_parameter_jet ((S r hr).differentiableAt (by norm_num)))

end StaticArealFamily

#print axioms StaticArealFamily.actual_regular_chart_from_potential
end AdS4CFT3.Scalar.Thermal.Homogeneous
