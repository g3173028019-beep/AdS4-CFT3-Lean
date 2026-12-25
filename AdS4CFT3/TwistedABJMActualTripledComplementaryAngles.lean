import AdS4CFT3.TwistedABJMActualTripledComplementaryFourierEdges
import AdS4CFT3.TwistedABJMActualTripledMixedSectorLift

/-! # The actual complementary two-parameter mixed source
Physical positive balanced base angles (a,c,π-a,π-c), with independent a,c,
produce the exact two distinct antipodal pair fugacities on the mixed
three-sheet lift. This is a genuine physical source locus. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary

def actualComplementaryAngles (a c:ℝ):Fin 4→ℝ:=![a,c,Real.pi-a,Real.pi-c]
def complementaryUpperAngle (a c:ℝ):Fin 2→ℝ:=![Real.pi-a,Real.pi-c]
def actualComplementaryB (a c:ℝ)(i:Fin 2):ℂ:=Complex.exp (I*(((complementaryUpperAngle a c i)/3:ℝ):ℂ))

theorem actual_complementary_base_physical(a c:ℝ)(A:0<a)(A':a<Real.pi)(C:0<c)(C':c<Real.pi):
    (∀i,0<actualComplementaryAngles a c i∧actualComplementaryAngles a c i<Real.pi)∧
    ∑i:Fin 4,actualComplementaryAngles a c i=2*Real.pi:=by
  constructor
  · intro i
    fin_cases i
    · exact ⟨A,A'⟩
    · exact ⟨C,C'⟩
    · change 0<Real.pi-a∧Real.pi-a<Real.pi
      constructor <;>linarith
    · change 0<Real.pi-c∧Real.pi-c<Real.pi
      constructor <;>linarith
  · rw [Fin.sum_univ_four]
    simp [actualComplementaryAngles]
    ring

theorem actual_complementary_B_ne_zero(a c:ℝ)(i:Fin 2):actualComplementaryB a c i≠0:=Complex.exp_ne_zero _

theorem actual_complementary_B_unit(a c:ℝ)(i:Fin 2):‖actualComplementaryB a c i‖=1:=by
  rw [actualComplementaryB,Complex.norm_exp]
  simp

theorem actual_complementary_B_cube(a c:ℝ)(i:Fin 2):
    (actualComplementaryB a c i)^3=Complex.exp (I*(complementaryUpperAngle a c i:ℂ)):=by
  rw [actualComplementaryB,←Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem antipodal_exp_aux(t:ℝ):Complex.exp (I*(((t+2*Real.pi)/3:ℝ):ℂ))=
    -(Complex.exp (I*(((Real.pi-t)/3:ℝ):ℂ)))⁻¹:=by
  have E:I*(((t+2*Real.pi)/3:ℝ):ℂ)=(Real.pi:ℂ)*I+ -(I*(((Real.pi-t)/3:ℝ):ℂ)):=by
    push_cast
    ring
  rw [E,Complex.exp_add,Complex.exp_pi_mul_I,Complex.exp_neg,neg_one_mul]

theorem actual_complementary_tripled_fugacity(a c:ℝ):
    actualPhysicalAngleFugacity (actualTripledMixedAngles (actualComplementaryAngles a c))=
      splitFugacity (actualComplementaryB a c):=by
  funext i
  fin_cases i
  · exact antipodal_exp_aux a
  · exact antipodal_exp_aux c
  · simp [actualPhysicalAngleFugacity,actualTripledMixedAngles,actualComplementaryAngles,splitFugacity,actualComplementaryB,complementaryUpperAngle]
  · simp [actualPhysicalAngleFugacity,actualTripledMixedAngles,actualComplementaryAngles,splitFugacity,actualComplementaryB,complementaryUpperAngle]

theorem actual_complementary_tripled_powered_fugacity(a c:ℝ):
    powered 3 (splitFugacity (actualComplementaryB a c))=
      actualPhysicalAngleFugacity (actualComplementaryAngles a c):=by
  rw [←actual_complementary_tripled_fugacity,actual_tripled_mixed_powered_fugacities]

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_complementary_tripled_fugacity
