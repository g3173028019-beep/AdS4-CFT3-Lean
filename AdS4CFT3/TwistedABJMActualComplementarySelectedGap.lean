import AdS4CFT3.TwistedABJMActualTripledComplementaryPressureJoined
import AdS4CFT3.TwistedABJMActualTripledSelectedShapeCompetition

/-! # A physical complementary split with strict cyclic competition.

Both the original base and its tripled source lie in the
exact complementary transverse-control family. Unlike the
generic sample comparison, the quantitative lower transverse
estimate here is already a theorem without a wall separation
hypothesis. No integer-independence claim is made for this
complementary locus. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Set Filter

def actualComplementaryGapSample:Angles:=![1/1000,1/5,499/1000,3/10]

def actualComplementaryGapA:ℝ:=2*Real.pi/1000
def actualComplementaryGapC:ℝ:=2*Real.pi/5

theorem actual_complementary_gap_parameters:
    0<actualComplementaryGapA∧actualComplementaryGapA<Real.pi∧
    0<actualComplementaryGapC∧actualComplementaryGapC<Real.pi∧
    actualComplementaryGapA<actualComplementaryGapC:=by
  unfold actualComplementaryGapA actualComplementaryGapC
  exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos],by linarith [Real.pi_pos],
    by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

theorem actual_complementary_gap_angles:
    actualComplementaryAngles actualComplementaryGapA actualComplementaryGapC=
    selectedPhysicalChemicalAngle actualComplementaryGapSample:=by
  funext i
  fin_cases i <;> norm_num [actualComplementaryGapSample,actualComplementaryAngles,
    selectedPhysicalChemicalAngle,actualComplementaryGapA,actualComplementaryGapC] <;>ring

theorem actual_complementary_gap_physical:
    principalAngles actualComplementaryGapSample∧centralPrincipalAngles actualComplementaryGapSample:=by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i;fin_cases i <;>norm_num [actualComplementaryGapSample]
  · norm_num [actualComplementaryGapSample,Fin.sum_univ_four]
  · intro i;fin_cases i <;>norm_num [actualComplementaryGapSample]

theorem actual_complementary_gap_doublets:
    actualComplementaryGapSample 0≠actualComplementaryGapSample 1∧
    actualComplementaryGapSample 2≠actualComplementaryGapSample 3:=by
  norm_num [actualComplementaryGapSample]

theorem actual_complementary_gap_shape:
    9*selectedGenusThreeShapeSquared (actualTripledNormalizedAngles actualComplementaryGapSample)<
      selectedGenusThreeShapeSquared actualComplementaryGapSample:=by
  norm_num [selectedGenusThreeShapeSquared,actualTripledNormalizedAngles,actualComplementaryGapSample,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]

theorem actual_complementary_gap_coefficient {κ:ℕ}(hκ:0<κ):
    selectedGenusThreePhysicalCoefficient (3*κ) (actualTripledNormalizedAngles actualComplementaryGapSample)<
      selectedGenusThreePhysicalCoefficient κ actualComplementaryGapSample/Real.sqrt 3:=
  actual_tripled_selected_coefficient_competition hκ actual_complementary_gap_physical.2
    (actual_tripled_normalized_principal _ actual_complementary_gap_physical.1 actual_complementary_gap_physical.2).2
    actual_complementary_gap_shape

theorem actual_tripled_complementary_gap_target:
    actualTripledMixedAngles (actualComplementaryAngles actualComplementaryGapA actualComplementaryGapC)=
      actualComplementaryAngles ((actualComplementaryGapA+2*Real.pi)/3)
        ((actualComplementaryGapC+2*Real.pi)/3):=by
  funext i
  fin_cases i <;> norm_num [actualTripledMixedAngles,actualComplementaryAngles] <;>ring

#print axioms actual_complementary_gap_shape
#print axioms actual_complementary_gap_coefficient
#print axioms actual_tripled_complementary_gap_target
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
