import AdS4CFT3.D4FluxActualOneFormHarmonicCoordinates
import AdS4CFT3.D4FluxActualVectorCartanNormalSection
import AdS4CFT3.D4FluxActualHaarFormHilbertRestriction

/-! # Exact original transverse vector / physical tangent harmonic one-form equivalence

The actual singleton coefficient inverse turns any original
grade-one homogeneous tangent harmonic form into its genuine
Cartesian harmonic vector field. Original radial contraction
vanishing is literal polynomial tangency. The true harmonic
vector's divergence vanishes by the original Laplace-normal
identity. Thus the previous actual transverse vector kernel
and original tangent harmonic one-form module are genuinely
linearly equivalent, at degree n+1. This is not a separate
model of vector-valued spherical harmonics.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOneFormTransverseEquiv
open D4FluxActualOneFormCartesianCoordinates
open D4FluxActualVectorCartanNormalSection (Transverse vectorNormalMap actual_transverse_constraints)
open D4FluxActualVectorSpinCoexactBridge (vectorForm vectorForm_tangent form_radial)
open D4FluxActualTensorVectorHarmonic
open D4FluxActualTensorRankMaps (vecDivMap)
open D4FluxActualTensorPolynomialTT
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (S)
open D4FluxActualAmbientFormEvaluation (coeff coeff_euler)
open D4FluxActualHaarFormHilbertRestriction (coeff_derivative)
open D4FluxAmbientFormOscillator (Axis degree euler lap radial compose_apply)
open D4FluxAmbientTangentialHarmonicFormLift (tangentHarmonic tangent_mem)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

open D4FluxActualOneFormHarmonicCoordinates
  (readOne_harmonic_of_tangent readOne_normal_of_tangent readOne_div_of_tangent)

def oneFormEquiv (n:ℕ):Transverse n≃ₗ[ℂ]tangentHarmonic actual ((n+1:ℕ):ℂ) 1 where
  toFun v:=⟨vectorForm v.val.val.val,vectorForm_tangent
    ⟨(actual_transverse_constraints n v).1,(actual_transverse_constraints n v).2.2,(actual_transverse_constraints n v).2.1⟩⟩
  invFun T:=⟨⟨⟨readOne T.val,(V_mem _ _).mpr (readOne_harmonic_of_tangent T.2)⟩,
    LinearMap.mem_ker.mpr (Subtype.ext (readOne_div_of_tangent T.2))⟩,
    LinearMap.mem_ker.mpr (Subtype.ext (readOne_normal_of_tangent T.2))⟩
  left_inv v:=Subtype.ext (Subtype.ext (Subtype.ext (actual_readOne_write v.val.val.val)))
  right_inv T:=Subtype.ext (actual_write_readOne ((tangent_mem actual _ _ _).mp T.2).1.1.2)
  map_add' v w:=Subtype.ext (map_add vectorFormLin v.val.val.val w.val.val.val)
  map_smul' c v:=Subtype.ext (map_smul vectorFormLin c v.val.val.val)

end D4FluxActualOneFormTransverseEquiv
#print axioms AdS4CFT3.D4FluxActualOneFormTransverseEquiv.oneFormEquiv
