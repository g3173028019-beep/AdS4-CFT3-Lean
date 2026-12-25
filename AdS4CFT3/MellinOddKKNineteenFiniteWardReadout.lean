import AdS4CFT3.MellinOddKKNineteenWardObservables
import AdS4CFT3.MellinOddKKTwistNineteenWardReduction
import AdS4CFT3.MellinOddKKSixthJoinedPrefix6
import AdS4CFT3.MellinOddKKFiniteTwistWardUnits
/-!
# Attach twist nineteen to its original finite signed Ward observations

Only the nine external charges 3,5,…,19 are observed. Each has a
different Ward depth. The historical boundary below these two new
diagonals is attached by the CP48 named exports, not by re-evaluating
any interpolation nodes after cloud restoration.
-/
namespace AdS4CFT3.MellinOddKKNineteenFiniteWardReadout
open Finset
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFiniteTwistTreeLoop (Inputs)
open MellinOddKKFiniteTwistCutFrame (gravity contact free tree loop charge)
open MellinOddKKNineteenSpectralTable (response coefficient mass)
open MellinOddKKNineteenWardObservables (Earlier)
noncomputable section

theorem boundary (H:Inputs 8) : Earlier := by
  refine ⟨?_,?_,?_⟩
  · have O:=H 0 (by decide)
    rw [show oddCharge 0=3 by norm_num [oddCharge]] at O
    intro i j d
    exact MellinOddKKTwistNineteenWardReduction.earlier3 O i j (by omega)
  · have O:=H 1 (by decide)
    rw [show oddCharge 1=5 by norm_num [oddCharge]] at O
    intro i j d
    exact MellinOddKKTwistNineteenWardReduction.earlier5 O i j (by omega)
  · intro b lo hi i j d
    have hp:1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
    exact MellinOddKKSixthJoinedPrefix6.rows hp (H b hi) (by omega) (by omega)

theorem physical {Y:ℕ→ℕ→ℕ→ℝ} (history:Inputs 8)
    (raw:MellinOddKKFiniteTwistWardUnits.Inputs 8 Y) {m l b:ℕ}
    (shape:m+l≤8) (channel:b≤m) :
    Y b (m-b) l=(gravity b:ℝ)*(coefficient b (m-b) l:ℝ) := by
  have reg:1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
  rw [MellinOddKKFiniteTwistWardUnits.finite reg (raw b (by omega)) (m-b) l (by omega),
    MellinOddKKNineteenWardObservables.resolved (boundary history) shape channel]

theorem actual_cut {Y:ℕ→ℕ→ℕ→ℝ} (H:Inputs 8)
    (R:MellinOddKKFiniteTwistWardUnits.Inputs 8 Y):
    MellinOddKKFiniteTwistWardUnits.measured 8 Y (fun _=>1)=(loop 8:ℝ):=by
  rw [←MellinOddKKNineteenSpectralTable.independently_summed]
  unfold MellinOddKKFiniteTwistWardUnits.measured
  push_cast
  apply sum_congr rfl
  intro b hb
  rw [physical H R (by decide:8+0≤8) (by have:=mem_range.mp hb;omega)]
  unfold mass tree MellinOddKKNineteenSpectralTable.scalar
  push_cast;ring
#print axioms actual_cut
end
end AdS4CFT3.MellinOddKKNineteenFiniteWardReadout
