import AdS4CFT3.TwistedABJMActualTripledComplementaryPhysicalSlopes
import AdS4CFT3.TwistedABJMActualTripledComplementaryTransverseActivation
import AdS4CFT3.TwistedABJMActualTripledMixedHandleRatio

/-! # True transverse activation throughout the complementary physical split locus
The actual mixed lift of every regular natural-strip base on the positive
balanced two-parameter complementary source has nonzero transverse product.
In particular, the actual all-rank positive triangular branch provides
physical active mixed vacua on this locus. This is only a nonzero result,
not an estimate of the absolute determinant growth. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal (block)
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
variable {N κ:ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

attribute [local irreducible] characterMode sheetEntry physicalSheetEdges in
theorem actual_complementary_split_transverse_nonzero(ω:ℂ)(hω:IsPrimitiveRoot ω 3)(hκ:0<κ)
    (a c:ℝ)(A:0<a)(A':a<Real.pi)(C:0<c)(C':c<Real.pi)
    (w:CoeffPoint N)(S:actualSplitCartanStrip (actualComplementaryAngles a c) w)(u v:Fin N→ℂ)
    (X:quotientPoint 3 u=lowerTuple (actualExpCartanLogPoint w))
    (Y:quotientPoint 3 v=upperTuple (actualExpCartanLogPoint w)):
    actualTripledTransverseDet ω κ (actualComplementaryAngles a c) u v≠0:=by
  let b:=actualComplementaryB a c
  have T:=actual_complementary_transverse_det_nonzero hω (k:=3*κ) (by omega) b
    (actual_complementary_B_ne_zero a c) (actual_complementary_B_unit a c) u v
    (actual_complementary_quotient_u_ne_zero w u X) (actual_complementary_quotient_v_ne_zero w v Y)
    (actual_complementary_physical_regular a c A A' C C' w S u v X Y)
    (actual_complementary_physical_slopes a c A A' C C' w S u v X Y)
  unfold actualTripledTransverseDet
  rw [actual_complementary_tripled_fugacity]
  unfold transverseProduct
  rw [show univ.erase (0:Fin 3)={1,2} by decide,Finset.prod_insert (by decide: (1:Fin 3)∉({2}:Finset (Fin 3))),Finset.prod_singleton]
  have TT:=mul_ne_zero T.1 T.2
  simpa only [block,b] using TT

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_complementary_split_transverse_nonzero
