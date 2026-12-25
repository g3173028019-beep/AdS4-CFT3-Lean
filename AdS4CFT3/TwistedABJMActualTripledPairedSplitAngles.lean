import AdS4CFT3.TwistedABJMActualTripledAntipodalFourierEdges
import AdS4CFT3.TwistedABJMActualTripledMixedSectorLift
/-! # Actual physical paired split fugacities
Separate the literal balanced angle family and exact mixed
antipodal fugacity identity from the larger on-shell activation
interface. No spectral or active-vacuum assumption is needed.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal
def actualPairedBaseAngles(a:ℝ):Fin 4→ℝ:=![a,a,Real.pi-a,Real.pi-a]

def actualPairedMixedB(a:ℝ):ℂ:=Complex.exp (I*(((Real.pi-a)/3:ℝ):ℂ))

theorem actual_paired_base_physical(a:ℝ)(A:0<a)(B:a<Real.pi):
    (∀i,0<actualPairedBaseAngles a i∧actualPairedBaseAngles a i<Real.pi)∧
    ∑i:Fin 4,actualPairedBaseAngles a i=2*Real.pi:=by
  constructor
  · intro i
    fin_cases i
    · exact ⟨A,B⟩
    · exact ⟨A,B⟩
    · change 0<Real.pi-a∧Real.pi-a<Real.pi
      constructor <;>linarith
    · change 0<Real.pi-a∧Real.pi-a<Real.pi
      constructor <;>linarith
  · rw [Fin.sum_univ_four]
    simp [actualPairedBaseAngles]
    ring

theorem actual_paired_tripled_fugacity(a:ℝ):
    actualPhysicalAngleFugacity (actualTripledMixedAngles (actualPairedBaseAngles a))=
      pairedFugacity (actualPairedMixedB a):=by
  have E:Complex.exp (I*(((a+2*Real.pi)/3:ℝ):ℂ))= -(actualPairedMixedB a)⁻¹:=by
    have A:I*(((a+2*Real.pi)/3:ℝ):ℂ)=(Real.pi:ℂ)*I+ -(I*(((Real.pi-a)/3:ℝ):ℂ)):=by
      push_cast;ring
    rw [A,Complex.exp_add,Complex.exp_pi_mul_I,Complex.exp_neg,actualPairedMixedB,neg_one_mul]
  funext i
  fin_cases i
  · exact E
  · exact E
  · simp [actualPhysicalAngleFugacity,actualTripledMixedAngles,actualPairedBaseAngles,pairedFugacity,actualPairedMixedB]
  · simp [actualPhysicalAngleFugacity,actualTripledMixedAngles,actualPairedBaseAngles,pairedFugacity,actualPairedMixedB]

theorem actual_paired_tripled_powered_fugacity(a:ℝ):
    powered 3 (pairedFugacity (actualPairedMixedB a))=
      actualPhysicalAngleFugacity (actualPairedBaseAngles a):=by
  rw [←actual_paired_tripled_fugacity,actual_tripled_mixed_powered_fugacities]


end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_paired_tripled_fugacity
