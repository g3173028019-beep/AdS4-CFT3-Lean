import AdS4CFT3.ThermalHairHomogeneousUniformRadialMixedDerivative

/-! # Local uniform first-jet regularity for exterior nonlinear families

No Banach regularity across the horizon or the logarithmic UV
end is imposed by this record. At each finite exterior radius
there is a nonsingular radial window supporting a genuinely
parameter-differentiable continuous on-shell radial derivative
profile. These local first-order conditions discharge both
mixed derivatives needed for the full Einstein--KG variation,
for real original and complex lifted fields. The tangent is
the actual fixed-areal-radius ordinary parameter derivative.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory
open scoped Topology Interval

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

structure UniformRadialFamilyFirstJet (R t:ℝ) (F:ℝ→ℝ→E) : Prop where
  parameter : ∀r>R,DifferentiableAt ℝ (fun s=>F s r) t
  radialProfile : ∀r>R,∃l h:ℝ,∃U:r∈Ioo l h,
    ∃Q:ℝ→C(Icc l h,E),∃Q1:C(Icc l h,E),
      HasDerivAt Q Q1 t∧
      (∀ᶠ s in 𝓝 t,∀x∈Ioo l h,
        HasDerivAt (F s) (uniformRadialReadout (U.1.trans U.2).le (Q s) x) x)

def uniformFamilyVariation {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:ℝ→ℝ→E) (t r:ℝ):E:=deriv (fun s=>F s r) t

namespace UniformRadialFamilyFirstJet
variable {R t:ℝ} {F:ℝ→ℝ→E} (A:UniformRadialFamilyFirstJet R t F)
include A

theorem parameter_jet {r:ℝ} (hr:R<r):HasDerivAt (fun s=>F s r) (uniformFamilyVariation F t r) t:=
  (A.parameter r hr).hasDerivAt

theorem mixed_radial_parameter_jet {r:ℝ} (hr:R<r):
    DifferentiableAt ℝ (uniformFamilyVariation F t) r∧
    HasDerivAt (fun s=>deriv (F s) r) (deriv (uniformFamilyVariation F t) r) t:=by
  obtain ⟨l,h,U,Q,Q1,H,D⟩:=A.radialProfile r hr
  obtain ⟨V,P⟩:=uniform_radial_parameter_mixed_jet U (A.parameter_jet hr) H D
  exact ⟨V.differentiableAt,P.congr_deriv V.deriv.symm⟩

theorem radial_parameter_jet {r:ℝ} (hr:R<r):
    HasDerivAt (uniformFamilyVariation F t) (deriv (fun s=>deriv (F s) r) t) r:=by
  obtain ⟨V,P⟩:=A.mixed_radial_parameter_jet hr
  exact V.hasDerivAt.congr_deriv P.deriv.symm

theorem fixed_radial_jet {r:ℝ} (hr:R<r):
    DifferentiableAt ℝ (F t) r:=by
  obtain ⟨l,h,U,Q,Q1,H,D⟩:=A.radialProfile r hr
  exact (D.self_of_nhds r U).differentiableAt

end UniformRadialFamilyFirstJet

#print axioms UniformRadialFamilyFirstJet.mixed_radial_parameter_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
