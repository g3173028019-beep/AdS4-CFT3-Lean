import AdS4CFT3.D4FluxActualABJMChiralMixedComplexStructure
import AdS4CFT3.D4FluxActualHolomorphicModeLensSelection
import AdS4CFT3.D4FluxActualABJMChiralSignedRowSelection

/-! # True full Hopf character of the mixed ABJM chiral mode

The actual geometric Hopf pullback acts on each literal
A complex coordinate with charge +1 and each B coordinate
with −1. Thus the actual chiral harmonic monomial has the
exact signed gauge charge #A−#B, distinct from the total
BPS matter degree. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralMixedHopfCharge
open MvPolynomial
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualIndependentComplexPhaseWeights (coordinate sign)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis nullX null_odd weight_even weight_odd)
open D4FluxActualABJMChiralMixedComplexStructure (mixedMode mixedCoord handed)
open D4FluxActualABJMChiralSignedRowSelection (countA countB signedWeight)
open D4FluxActualFormCircleCharacter (phase phase_add_charge)
open D4FluxActualFormHopfPullback (polyRotate polyRotate_null phase_nat_mul)
open D4FluxActualHolomorphicModeLensSelection (coordinate_null)
theorem coordinate_negative_null (a:Fin 4):coordinate false a=nullX (oddAxis a):=by
  rw [coordinate,nullX,null_odd,smul_eq_C_mul]
  simp [sign,sub_eq_add_neg]
def planeCharge (a:Fin 4):ℤ:=if handed a then 1 else -1
theorem mixed_coord_hopf (a:Fin 4) (t:ℝ):
    polyRotate t (mixedCoord a)=phase (planeCharge a) t • mixedCoord a:=by
  by_cases H:handed a
  · simp only [mixedCoord,planeCharge,H,if_true,coordinate_null,polyRotate_null,weight_even]
  · simp [Bool.eq_false_iff.mpr H,mixedCoord,planeCharge,coordinate_negative_null,polyRotate_null,weight_odd]
theorem true_mixed_charge (e:Ex) (t:ℝ):
    polyRotate t (mixedMode e)=phase (signedWeight (e:Fin 4→ℕ)) t • mixedMode e:=by
  rw [mixedMode,map_prod]
  simp_rw [map_pow,mixed_coord_hopf,smul_pow,Finset.prod_smul]
  apply congrArg (fun z:ℂ=>z • ∏a:Fin 4,mixedCoord a^e a)
  rw [Fin.prod_univ_four]
  rw [show planeCharge 0=1 by decide,show planeCharge 1=1 by decide,
    show planeCharge 2= -1 by decide,show planeCharge 3= -1 by decide]
  simp_rw [←phase_nat_mul,←phase_add_charge]
  simp only [mul_one,mul_neg_one]
  unfold signedWeight countA countB
  push_cast
  congr 1
  ring
end AdS4CFT3.D4FluxActualABJMChiralMixedHopfCharge
#print axioms AdS4CFT3.D4FluxActualABJMChiralMixedHopfCharge.true_mixed_charge
