import AdS4CFT3.TwistedABJMActualTripledGenericWallAngles
import AdS4CFT3.TwistedABJMActualTripledGenericLocalWorkObstruction

/-! # Actual physical centered signed-work failure at a regular angular wall edge
The lower-wall original shifted edge at radial modulus two has conjugate
lower normalized q and both upper q=2. Exactly d1=-d0<0, d2=d3=0;
physical P0 and P1 are distinct unit phases. Hence the true centered
four-letter work at the explicit two-node test vector is negative.
This is the physical obstruction to a universal edgewise dissipative
extension of the complementary proof. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
open AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection

def actualShiftedD(φ:Fin 4→ℝ)(z:ℂ)(a:Fin 4):ℝ:=
    -(centeredLetterSlope (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)) (actualGenericShiftedLift φ z) a).im

def actualShiftedTwists(φ:Fin 4→ℝ):Fin 4→ℂ:=meanTwist (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))

def actualShiftedPhysicalWork(φ:Fin 4→ℝ)(z:ℂ):ℝ:=
    fourLocalWork (actualShiftedD φ z) (actualShiftedTwists φ) (actualShiftedTwists φ 0-actualShiftedTwists φ 1) 1

theorem actual_shifted_d_formula(φ:Fin 4→ℝ)(z:ℂ)(a:Fin 4):
    actualShiftedD φ z a= -(if a.val<2 then (1:ℝ) else -1)*
      (3*(actualGenericShiftedQ φ z a).im/Complex.normSq (1-actualGenericShiftedQ φ z a)):=by
  rw [actualShiftedD,actual_generic_shifted_slope]
  fin_cases a
  · change -((1:ℂ)*(3*(actualGenericShiftedQ φ z 0)/(1-(actualGenericShiftedQ φ z 0))+(3/2:ℂ))).im= -(1:ℝ)*(3*(actualGenericShiftedQ φ z 0).im/Complex.normSq (1-(actualGenericShiftedQ φ z 0)))
    rw [one_mul,centered_rational_im];ring
  · change -((1:ℂ)*(3*(actualGenericShiftedQ φ z 1)/(1-(actualGenericShiftedQ φ z 1))+(3/2:ℂ))).im= -(1:ℝ)*(3*(actualGenericShiftedQ φ z 1).im/Complex.normSq (1-(actualGenericShiftedQ φ z 1)))
    rw [one_mul,centered_rational_im];ring
  · change -((-1:ℂ)*(3*(actualGenericShiftedQ φ z 2)/(1-(actualGenericShiftedQ φ z 2))+(3/2:ℂ))).im= -(-1:ℝ)*(3*(actualGenericShiftedQ φ z 2).im/Complex.normSq (1-(actualGenericShiftedQ φ z 2)))
    rw [neg_one_mul,Complex.neg_im,centered_rational_im];ring
  · change -((-1:ℂ)*(3*(actualGenericShiftedQ φ z 3)/(1-(actualGenericShiftedQ φ z 3))+(3/2:ℂ))).im= -(-1:ℝ)*(3*(actualGenericShiftedQ φ z 3).im/Complex.normSq (1-(actualGenericShiftedQ φ z 3)))
    rw [neg_one_mul,Complex.neg_im,centered_rational_im];ring

theorem actual_wall_work_lower_first(a c:ℝ)(A:0<a)(C':c<Real.pi)(AC:a<c):
    0<actualShiftedD (actualUpperEqualSplit a c) actualLowerWallEdge 0:=by
  have P:=actual_wall_lower_q_im_neg a c A C' AC
  let q:=actualGenericShiftedQ (actualUpperEqualSplit a c) actualLowerWallEdge 0
  have H:0<Complex.normSq (1-q):=Complex.normSq_pos.mpr (sub_ne_zero.mpr (actual_wall_q_not_one a c A C' AC 0).symm)
  rw [actual_shifted_d_formula]
  norm_num only [show (0:Fin 4).val<2 by decide,if_pos,neg_mul,one_mul]
  have E:0< -(3*q.im/Complex.normSq (1-q)):=neg_pos.mpr (div_neg_of_neg_of_pos (by linarith) H)
  exact E

theorem actual_wall_work_lower_opposite(a c:ℝ):
    actualShiftedD (actualUpperEqualSplit a c) actualLowerWallEdge 1= -actualShiftedD (actualUpperEqualSplit a c) actualLowerWallEdge 0:=by
  rw [actual_shifted_d_formula,actual_shifted_d_formula,actual_wall_lower_q_conj]
  simp only [show (0:Fin 4).val<2 by decide,show (1:Fin 4).val<2 by decide,if_pos,Complex.conj_im,Complex.normSq_eq_norm_sq]
  rw [show 1-conj (actualGenericShiftedQ (actualUpperEqualSplit a c) actualLowerWallEdge 0)=
    conj (1-actualGenericShiftedQ (actualUpperEqualSplit a c) actualLowerWallEdge 0) by rw [map_sub,map_one],Complex.norm_conj]
  ring

theorem actual_wall_work_upper_zero(a c:ℝ):
    actualShiftedD (actualUpperEqualSplit a c) actualLowerWallEdge 2=0∧
      actualShiftedD (actualUpperEqualSplit a c) actualLowerWallEdge 3=0:=by
  constructor
  · rw [actual_shifted_d_formula,(actual_wall_upper_q a c).1]
    norm_num
  · rw [actual_shifted_d_formula,(actual_wall_upper_q a c).2]
    norm_num

theorem actual_wall_distinct_lower_twists(a c:ℝ)(A:0<a)(A':a<Real.pi)(C:0<c)(C':c<Real.pi)(AC:a<c):
    actualShiftedTwists (actualUpperEqualSplit a c) 0≠actualShiftedTwists (actualUpperEqualSplit a c) 1:=by
  intro H
  have Q:=actual_mixed_twist_injective_angle (actualUpperEqualSplit a c)
    (actual_upper_equal_physical a c A A' C C').1 0 1 H
  change 2*(a-Real.pi)/3=2*(c-Real.pi)/3 at Q
  linarith

theorem actual_upper_equal_wall_negative_work(a c:ℝ)(A:0<a)(A':a<Real.pi)(C:0<c)(C':c<Real.pi)(AC:a<c):
    actualShiftedPhysicalWork (actualUpperEqualSplit a c) actualLowerWallEdge<0:=by
  unfold actualShiftedPhysicalWork
  apply four_local_negative_work
  · exact actual_wall_work_lower_first a c A C' AC
  · exact actual_wall_work_lower_opposite a c
  · exact (actual_wall_work_upper_zero a c).1
  · exact (actual_wall_work_upper_zero a c).2
  · exact mean_twist_unit _ (actual_mixed_fugacity_unit _) 0
  · exact mean_twist_unit _ (actual_mixed_fugacity_unit _) 1
  · exact actual_wall_distinct_lower_twists a c A A' C C' AC

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_upper_equal_wall_negative_work
