import AdS4CFT3.TwistedABJMActualTripledComplementaryPhysicalSlopes
import AdS4CFT3.TwistedABJMActualTripledComplementaryTransverseActivation

/-! # Actual physical complementary mixed source: both true Fourier blocks active
Keep the literal physical block matrices rather than the product of their
determinants; this avoids expansion of the older generic determinant
instance when the color type is concretely Fin N. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal (block)
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
variable {N κ:ℕ}
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] block in
theorem actual_complementary_split_blocks_nonzero(ω:ℂ)(hω:IsPrimitiveRoot ω 3)(hκ:0<κ)
    (a c:ℝ)(A:0<a)(A':a<Real.pi)(C:0<c)(C':c<Real.pi)
    (w:CoeffPoint N)(S:actualSplitCartanStrip (actualComplementaryAngles a c) w)(u v:Fin N→ℂ)
    (X:quotientPoint 3 u=lowerTuple (actualExpCartanLogPoint w))
    (Y:quotientPoint 3 v=upperTuple (actualExpCartanLogPoint w)):
    (block ω ((3*κ:ℕ):ℂ) (actualPhysicalAngleFugacity (actualTripledMixedAngles (actualComplementaryAngles a c))) u v 1).det≠0∧
    (block ω ((3*κ:ℕ):ℂ) (actualPhysicalAngleFugacity (actualTripledMixedAngles (actualComplementaryAngles a c))) u v 2).det≠0:=by
  rw [actual_complementary_tripled_fugacity]
  exact actual_complementary_transverse_det_nonzero hω (k:=3*κ) (by omega) (actualComplementaryB a c)
    (actual_complementary_B_ne_zero a c) (actual_complementary_B_unit a c) u v
    (actual_complementary_quotient_u_ne_zero w u X) (actual_complementary_quotient_v_ne_zero w v Y)
    (actual_complementary_physical_regular a c A A' C C' w S u v X Y)
    (actual_complementary_physical_slopes a c A A' C C' w S u v X Y)

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_complementary_split_blocks_nonzero
