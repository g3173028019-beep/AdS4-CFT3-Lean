import AdS4CFT3.M2ActualProtectedSchurRank
import AdS4CFT3.D4FluxActualHolomorphicModeLensSelection

/-! # Genuine measured single-cycle trace and its actual compact KK letter

The original opposite-null protected trace packet supported
at the positive single cycle maps under the proved measured
flavor equivalence to the literal selected-flavor power sum.
The corresponding row exponent is the same genuine highest
Hopf angular occupation, whose actual S⁷ Haar representative
has exact lens eigenvalue and local physical light mass
equation. Degree one is locally excluded from the propagating
light branch. This is a precise algebraic/linear angular
letter identification, not equality of normalized Haar and
boundary correlators or construction of every quantum operator.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2ActualProtectedSingleTraceKKLetter
open Finset MvPolynomial
open M2AllRankTraceGram (TraceCoefficients represented RealizedProtected)
open M2ActualProtectedSchurRank (measuredFlavorEquiv)
open M2ActualProtectedSymmetricQuotient (represented_diagonal measuredSymmetricEquiv)
open M2ActualProtectedDiagonalTraceSpace (DiagPoly diagMap diagMap_apply diagTrace)
open M2ActualProtectedDiagonalPowerTraces (actual_single_cycle_powerSum)
open D4FluxActualSchurQuotient (dress)
open D4FluxActualDressedAlternantPieri (powerSum)
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualIndependentComplexPhaseWeights (mode)
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep)
open D4FluxActualHolomorphicModeLensSelection (actual_mode_nonzero actual_scalar_lens_mode actual_hopf propagating_light)
open D4FluxActualScalarWeakLensTower (actualWeak eigen)
open D4FluxActualHaarFormCircleAction (turn)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxKKTraceFluxScalarMixing (ms kinetic)

def cyclePacket (d:ℕ):TraceCoefficients (d+1):=Pi.single (finRotate (d+1)) 1

theorem measured_cycle_diag (N d:ℕ):diagMap N (d+1) (cyclePacket d)=psum (Fin N) ℂ (d+1):=by
  rw [diagMap_apply,cyclePacket,Finset.sum_eq_single (finRotate (d+1))]
  · simpa using (actual_single_cycle_powerSum (N:=N) d)
  · intro t _ H
    simp [Pi.single_eq_of_ne H]
  · simp

theorem actual_measured_cycle_powerSum (N d:ℕ) (a:Fin 4):
    ((measuredFlavorEquiv N (d+1) a (represented N (cyclePacket d))).val)=
      powerSum (N:=N) 1 a (d+1):=by
  change dress 1 a ((measuredSymmetricEquiv N (d+1) (represented N (cyclePacket d))):DiagPoly N)=_
  rw [represented_diagonal,measured_cycle_diag]
  simp [dress,psum,powerSum]

def axisExponent (a:Fin 4) (d:ℕ):Ex:=Finsupp.single a d

theorem axis_degree (a:Fin 4) (d:ℕ):(axisExponent a d).degree=d:=by
  rw [axisExponent,Finsupp.degree_eq_sum]
  simp

def selectedKKLetter (a:Fin 4) (d:ℕ):H 0:=
  scalarRep (mode true (axisExponent a d))

theorem actual_single_trace_angular_letter (N d:ℕ) (a:Fin 4):
    ((measuredFlavorEquiv N (d+1) a (represented N (cyclePacket d))).val)=powerSum (N:=N) 1 a (d+1)∧
    selectedKKLetter a (d+1)≠0∧
    actualWeak 1 0 (eigen (d+1)) (selectedKKLetter a (d+1))∧
    (∀t:ℝ,turn 0 t (selectedKKLetter a (d+1))=phase ((d+1:ℕ):ℤ) t • selectedKKLetter a (d+1))∧
    (0<kinetic (d+1)↔2≤d+1)∧
    (((d+1:ℕ):ℝ)/2)*(((d+1:ℕ):ℝ)/2-3)=ms (d+1)/4:=by
  refine ⟨actual_measured_cycle_powerSum N d a,actual_mode_nonzero _,?_,?_,?_⟩
  · simpa only [axis_degree,selectedKKLetter] using
      (actual_scalar_lens_mode (k:=1) (by decide) (axisExponent a (d+1)) (one_dvd _))
  · intro t
    simpa only [axis_degree,selectedKKLetter] using actual_hopf (axisExponent a (d+1)) t
  · simpa only [axis_degree] using propagating_light (axisExponent a (d+1))

end M2ActualProtectedSingleTraceKKLetter
#print axioms AdS4CFT3.M2ActualProtectedSingleTraceKKLetter.actual_single_trace_angular_letter
