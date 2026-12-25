import AdS4CFT3.TwistedABJMActualTripledGenericMeanSecular
import AdS4CFT3.TwistedABJMActualTripledComplementaryDetEquality

/-! # The actual generic character determinant is centered det times a mean secular factor
The original four-letter transverse matrix is diagonal-similar to the
verified centered matrix plus the true rank-two correction. The only
factor not accounted for by the centered matrix is the physical 2×2
mean response determinant. This factor may not be replaced by 1 in a
true generic split source. All equalities are at finite actual rank. -/
noncomputable section
open scoped Classical Matrix ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection
open Complex Finset Matrix
open AdS4CFT3.Twisted.CyclicSector
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal (block scale)
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary (complementary_concrete_scale_det_ne_zero)
variable {N:ℕ}
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] block scale actualGenericBlockOne actualGenericBlockTwo in
theorem actual_generic_det_equal {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(k:ℕ)(Y:Flavors)(U:∀a,‖Y a‖=1)
    (u v:Fin N→ℂ)(nu:∀i,u i≠0)(nv:∀j,v j≠0)(R:∀i j,regular (powered 3 Y) ((v j/u i)^3)):
    (block ω k Y u v 1).det=(actualGenericBlockOne k Y u v).det∧
      (block ω k Y u v 2).det=(actualGenericBlockTwo k Y u v).det:=by
  have D:=complementary_concrete_scale_det_ne_zero u v nu nv
  have E:=congrArg Matrix.det (actual_generic_first_similarity hω k Y U u v nu R)
  have F:=congrArg Matrix.det (actual_generic_second_similarity hω k Y U u v nu R)
  simp only [Matrix.det_mul] at E F
  exact ⟨mul_left_cancel₀ D (E.trans (mul_comm _ _)),mul_right_cancel₀ D (F.trans (mul_comm _ _))⟩

def actualCenteredOne(k:ℕ)(Y:Flavors)(u v:Fin N→ℂ):Matrix (Node N) (Node N) ℂ:=
  fourTwistedMatrix k (actualFourSlopes Y u v) (fun a=>conj (meanTwist Y a))
def actualCenteredTwo(k:ℕ)(Y:Flavors)(u v:Fin N→ℂ):Matrix (Node N) (Node N) ℂ:=
  fourTwistedMatrix k (actualFourSlopes Y u v) (meanTwist Y)

attribute [local irreducible] block in
theorem original_generic_mode_one_secular {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(k:ℕ)(Y:Flavors)(U:∀a,‖Y a‖=1)
    (u v:Fin N→ℂ)(nu:∀i,u i≠0)(nv:∀j,v j≠0)(R:∀i j,regular (powered 3 Y) ((v j/u i)^3))
    (H:(actualCenteredOne k Y u v).det≠0):
    (block ω k Y u v 1).det=(actualCenteredOne k Y u v).det*
      meanSecularFactor (actualCenteredOne k Y u v) (conj (meanCorrection Y)) (meanCorrection Y):=by
  rw [(actual_generic_det_equal hω k Y U u v nu nv R).1]
  exact actual_mean_rank_two_det (actualCenteredOne k Y u v) (isUnit_iff_ne_zero.mpr H) _ _

attribute [local irreducible] block in
theorem original_generic_mode_two_secular {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(k:ℕ)(Y:Flavors)(U:∀a,‖Y a‖=1)
    (u v:Fin N→ℂ)(nu:∀i,u i≠0)(nv:∀j,v j≠0)(R:∀i j,regular (powered 3 Y) ((v j/u i)^3))
    (H:(actualCenteredTwo k Y u v).det≠0):
    (block ω k Y u v 2).det=(actualCenteredTwo k Y u v).det*
      meanSecularFactor (actualCenteredTwo k Y u v) (-meanCorrection Y) (-conj (meanCorrection Y)):=by
  rw [(actual_generic_det_equal hω k Y U u v nu nv R).2]
  exact actual_mean_rank_two_det (actualCenteredTwo k Y u v) (isUnit_iff_ne_zero.mpr H) _ _

end AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection
#print axioms AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection.original_generic_mode_one_secular
#print axioms AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection.original_generic_mode_two_secular
