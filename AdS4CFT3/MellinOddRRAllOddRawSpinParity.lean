import AdS4CFT3.MellinOddRRAllOddSourceContour
import AdS4CFT3.MellinOddKKCollinearDirectCrossing
import AdS4CFT3.MellinOddKKClosedCollinearProjection
/-!
# True current finite collinear parity for the complete odd RR raw row

At every odd twist the actual Pfaff action is the existing
physical angular reflection. The current unit-triangular
inverse and previously verified block reflection yield
the exact spin parity for the raw angular jet row.
For r>0 these are raw shell coefficients, NOT new
primary OPE coefficients: lower-twist descendants have
yet to be subtracted.
-/
namespace AdS4CFT3.MellinOddRRAllOddRawSpinParity
open Finset
open MellinOddRRAllOddBarnesCrossingKernel (aQ act w)
open MellinOddRRAllOddCrossedJets (row angular)
open MellinOddRRAllOddSourceContour (physicalRow)
open MellinOddKKLeadingBarnesSource (reflect)
open MellinOddKKCollinearSourceRecovery (expand recover)
open MellinOddKKClosedCollinearProjection (project)
noncomputable section

theorem actual_reflection (r:ℕ) (f:ℕ→ℚ):act r f=reflect (aQ r) f:=by
  funext n
  unfold act reflect w
  rfl

theorem parity (r J:ℕ) (f:ℕ→ℚ):
    project (aQ r) (act r f) J=(-1:ℚ)^J*project (aQ r) f J:=by
  have A:1/2<aQ r:=by unfold aQ;linarith [Nat.cast_nonneg (α:=ℚ) r]
  have R:expand (aQ r) (project (aQ r) f)=f:=
    recover (aQ r) (project (aQ r)) (fun g=>by funext n;exact MellinOddKKClosedCollinearProjection.inverse A g n) f
  have H:=MellinOddKKCollinearDirectCrossing.reflected (show 0<aQ r by linarith) (project (aQ r) f)
  rw [R,←actual_reflection] at H
  rw [H]
  exact MellinOddKKClosedCollinearProjection.inverse A _ J

def rawSpin (r J:ℕ):ℚ:=project (aQ r) (physicalRow r) J

theorem rawSpin_factor (r J:ℕ):rawSpin r J=
    MellinOddRRAllOddAbsoluteNormalization.ddFactor r*(1+(-1:ℚ)^J)*
      project (aQ r) (row r) J:=by
  unfold rawSpin physicalRow
  rw [MellinOddKKClosedCollinearProjection.linear]
  have E:project (aQ r) (angular r) J=
      project (aQ r) (row r) J+project (aQ r) (act r (row r)) J:=by
    unfold project angular
    simp only [mul_add,sum_add_distrib]
  rw [E,parity]
  ring

theorem odd_zero (r J:ℕ):rawSpin r (2*J+1)=0:=by
  rw [rawSpin_factor,pow_succ,pow_mul]
  norm_num

theorem even_factor (r J:ℕ):rawSpin r (2*J)=
    2*MellinOddRRAllOddAbsoluteNormalization.ddFactor r*project (aQ r) (row r) (2*J):=by
  rw [rawSpin_factor,pow_mul]
  norm_num <;> (try left) <;> ring

#print axioms parity
#print axioms odd_zero
end
end AdS4CFT3.MellinOddRRAllOddRawSpinParity
