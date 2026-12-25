import AdS4CFT3.ThermalHairHomogeneousUniformRadialFamily

/-! # Minimal ordinary mixed first jet of an actual areal family

Local uniform profile differentiability is a sufficient
analytic condition, not the only possible one. The actual
nonlinear Einstein--KG variation only needs: ordinary
parameter differentiability, ordinary radial differentiability
at the base, and the two equal mixed first derivative jets.
This interface allows a proven moving compact-coordinate
commutation theorem to discharge the very same input.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure ArealFamilyOrdinaryFirstJet (R t:ℝ) (F:ℝ→ℝ→E) : Prop where
  parameter : ∀r>R,DifferentiableAt ℝ (fun s=>F s r) t
  fixedRadial : ∀r>R,DifferentiableAt ℝ (F t) r
  variationRadial : ∀r>R,DifferentiableAt ℝ (uniformFamilyVariation F t) r
  mixed : ∀r>R,HasDerivAt (fun s=>deriv (F s) r) (deriv (uniformFamilyVariation F t) r) t

namespace ArealFamilyOrdinaryFirstJet
variable {R t:ℝ} {F:ℝ→ℝ→E} (A:ArealFamilyOrdinaryFirstJet R t F)
include A

theorem parameter_jet {r:ℝ} (hr:R<r):HasDerivAt (fun s=>F s r) (uniformFamilyVariation F t r) t:=
  (A.parameter r hr).hasDerivAt

theorem mixed_radial_parameter_jet {r:ℝ} (hr:R<r):
    DifferentiableAt ℝ (uniformFamilyVariation F t) r∧
    HasDerivAt (fun s=>deriv (F s) r) (deriv (uniformFamilyVariation F t) r) t:=
  ⟨A.variationRadial r hr,A.mixed r hr⟩

theorem radial_parameter_jet {r:ℝ} (hr:R<r):
    HasDerivAt (uniformFamilyVariation F t) (deriv (fun s=>deriv (F s) r) t) r:=
  (A.variationRadial r hr).hasDerivAt.congr_deriv (A.mixed r hr).deriv.symm

theorem fixed_radial_jet {r:ℝ} (hr:R<r):DifferentiableAt ℝ (F t) r:=A.fixedRadial r hr
end ArealFamilyOrdinaryFirstJet

theorem UniformRadialFamilyFirstJet.ordinary_first_jet [CompleteSpace E] {R t:ℝ} {F:ℝ→ℝ→E}
    (A:UniformRadialFamilyFirstJet R t F):ArealFamilyOrdinaryFirstJet R t F:=
  ⟨A.parameter,fun r hr=>A.fixed_radial_jet hr,
    fun r hr=>(A.mixed_radial_parameter_jet hr).1,fun r hr=>(A.mixed_radial_parameter_jet hr).2⟩

#print axioms UniformRadialFamilyFirstJet.ordinary_first_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
