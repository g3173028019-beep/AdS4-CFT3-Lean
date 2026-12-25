import AdS4CFT3.TwistedABJMActualTripledGenericRankTwoEdges
import AdS4CFT3.TwistedABJMActualTripledMixedSectorLift

/-! # Exact generic cube-root lift of an original shifted relative log edge
The genuine physical source θ and the exact lift r=e^{(z+iδ)/3}
recover the original normalized letter q for each flavor. This makes
edge-level physical counterexamples/estimates refer to the real original
matter poles rather than arbitrary free slopes. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex
open AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection

def actualGenericShiftedLift(φ:Fin 4→ℝ)(z:ℂ):ℂ:=Complex.exp ((z+I*(actualSplitAngleCenter φ:ℂ))/3)

def actualGenericCenteredAngle(φ:Fin 4→ℝ)(a:Fin 4):ℝ:=
  if a.val<2 then actualSplitAngleCenter φ-φ a else actualSplitAngleCenter φ+φ a

theorem actual_generic_shifted_lift_cube(φ:Fin 4→ℝ)(z:ℂ):
    (actualGenericShiftedLift φ z)^3=Complex.exp (z+I*(actualSplitAngleCenter φ:ℂ)):=by
  rw [actualGenericShiftedLift,←Complex.exp_natCast_mul]
  congr 1
  push_cast;ring

theorem normalized_letter_power(Y:Flavors)(r:ℂ)(d:ℕ)(a:Fin 4):
    (normalizedLetter Y r a)^d=normalizedLetter (powered d Y) (r^d) a:=by
  fin_cases a <;>simp [normalizedLetter,powered,div_pow,mul_pow]

theorem actual_generic_shifted_letter_cube(φ:Fin 4→ℝ)(z:ℂ)(a:Fin 4):
    (normalizedLetter (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)) (actualGenericShiftedLift φ z) a)^3=
      Complex.exp (z+I*(actualGenericCenteredAngle φ a:ℂ)):=by
  rw [normalized_letter_power,actual_tripled_mixed_powered_fugacities,actual_generic_shifted_lift_cube]
  fin_cases a
  · change Complex.exp (z+I*(actualSplitAngleCenter φ:ℂ))/Complex.exp (I*(φ 0:ℂ))=_
    rw [←Complex.exp_sub]
    congr 1
    change _=z+I*((actualSplitAngleCenter φ-φ 0:ℝ):ℂ)
    push_cast;ring
  · change Complex.exp (z+I*(actualSplitAngleCenter φ:ℂ))/Complex.exp (I*(φ 1:ℂ))=_
    rw [←Complex.exp_sub]
    congr 1
    change _=z+I*((actualSplitAngleCenter φ-φ 1:ℝ):ℂ)
    push_cast;ring
  · change Complex.exp (I*(φ 2:ℂ))*Complex.exp (z+I*(actualSplitAngleCenter φ:ℂ))=_
    rw [←Complex.exp_add]
    congr 1
    change _=z+I*((actualSplitAngleCenter φ+φ 2:ℝ):ℂ)
    push_cast;ring
  · change Complex.exp (I*(φ 3:ℂ))*Complex.exp (z+I*(actualSplitAngleCenter φ:ℂ))=_
    rw [←Complex.exp_add]
    congr 1
    change _=z+I*((actualSplitAngleCenter φ+φ 3:ℝ):ℂ)
    push_cast;ring

def actualGenericShiftedQ(φ:Fin 4→ℝ)(z:ℂ)(a:Fin 4):ℂ:=Complex.exp (z+I*(actualGenericCenteredAngle φ a:ℂ))

theorem actual_generic_shifted_slope(φ:Fin 4→ℝ)(z:ℂ)(a:Fin 4):
    centeredLetterSlope (actualPhysicalAngleFugacity (actualTripledMixedAngles φ)) (actualGenericShiftedLift φ z) a=
      orientationSign a*(3*actualGenericShiftedQ φ z a/(1-actualGenericShiftedQ φ z a)+(3/2:ℂ)):=by
  rw [centeredLetterSlope,rawLetterSlope,actual_generic_shifted_letter_cube]
  unfold actualGenericShiftedQ
  ring

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_generic_shifted_slope
