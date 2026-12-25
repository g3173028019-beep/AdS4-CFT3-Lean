import AdS4CFT3.MellinOddKKFiniteTwistPhysicalCut
import AdS4CFT3.MellinOddMixedRatio
import AdS4CFT3.MellinOddMixedMeasure
/-!
# Named archival dictionary from the new finite cut to the original ACR notebook

The microscopic quantities here are the original tree OPE, its free
Gamma norm, the physical momentum fraction, and the scalar coefficient
inverted from the complete one-loop Mellin notebook.  All rational
arithmetic and source extractions are supplied by the freshly verified
finite-basis modules. This adapter names the historical analytic outputs;
it does not claim an additional rebuild of their Gamma/Barnes tree.
-/
namespace AdS4CFT3.MellinOddKKFiniteTwistNotebookDictionary
open Finset
open MellinOddKKFiniteTwistCutFrame (gravity contact free charge aggregate loop)
open MellinOddKKR4 (ope ov og o)
open MellinEvenKKR4Physical (freeΓ C₄)
open MellinOddKKPhase (xO)
noncomputable section
theorem gravity_units (b:ℕ):gravity b=MellinOddMixedMeasure.g b:=rfl
theorem contact_units (m b:ℕ):contact m b=ov m b:=rfl
theorem free_units (m b:ℕ):free m b=og m b:=rfl
theorem charge_units (m b:ℕ):xO m b=(charge m b:ℝ):=MellinOddMixedMeasure.coord m b
theorem notebook {m:ℕ} (small:m≤7):MellinOddMixedInversion.mixed m=Real.pi^2*C₄ 1*(loop m:ℝ):=by
  have E:= (MellinOddKKFiniteTwistCutFrame.inverted_through_seven ⟨m,by omega⟩).2.2
  rw [MellinOddMixedRatio.normalized,E]
  rfl
theorem actual_amplitudes {m:ℕ} (small:m≤7) (old:MellinOddKKFiniteTwistTreeLoop.Inputs m)
    {Y:ℕ→ℕ→ℕ→ℝ} (raw:MellinOddKKFiniteTwistWardUnits.Inputs m Y) (F:ℝ→ℝ):
    (∑b∈range (m+1),4*Y b (m-b) 0*ope m b/freeΓ (o b) (o m)*F (xO m b))=
    (2*MellinOddMixedInversion.mixed m)*∑b∈range (m+1),(MellinOddKKFiniteTwistTreeLoop.data m b:ℝ)*F (xO m b):=by
  have E:(∑b∈range (m+1),4*Y b (m-b) 0*ope m b/freeΓ (o b) (o m)*F (xO m b))=
      2*Real.pi^2*C₄ 1*MellinOddKKFiniteTwistWardUnits.measured m Y F:=by
    unfold MellinOddKKFiniteTwistWardUnits.measured;rw [mul_sum]
    apply sum_congr rfl;intro b hb;have bound:b≤m:=by have:=mem_range.mp hb;omega
    rw [MellinOddKKR4.onorm _ _ bound,MellinOddKKR4.gnorm _ _ bound,charge_units,
      contact_units,free_units];ring
  rw [E,MellinOddKKFiniteTwistPhysicalCut.detect small old raw,notebook small]
  simp only [charge_units];ring
#print axioms actual_amplitudes
end
end AdS4CFT3.MellinOddKKFiniteTwistNotebookDictionary
