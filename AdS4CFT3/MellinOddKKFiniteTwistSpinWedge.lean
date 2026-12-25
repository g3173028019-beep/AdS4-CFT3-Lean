import AdS4CFT3.MellinOddKKFiniteTwistWardUnits
import AdS4CFT3.MellinOddKKSeventhInwardCharge3
import AdS4CFT3.MellinOddKKSixthFullCharge5
import AdS4CFT3.MellinOddKKSixthAnchorRecovery
/-!
# Entire charge-resolved spinning wedge in the same finite Ward data

The 120 distinct real moments sufficient for the last scalar cut also
resolve *every* Einstein OPE channel shown here: 36 pairs of odd twist
τ=2m+3 and even spin J=2l with m+l≤7, each carrying m+1 physical
charge bins. This result does not reuse the spin-zero free norm for
higher-spin cuts. It supplies separated spinning tree amplitudes.
-/
namespace AdS4CFT3.MellinOddKKFiniteTwistSpinWedge
open Finset
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSixthFiniteSource (Archive)
open MellinOddKKSixthTriangle (table)
open MellinOddKKSeventhLocalCompletion (patch)
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddKKFiniteTwistWardUnits (Inputs)

def resolved (m l b:ℕ):ℚ:=
  if b=0 then patch 3 MellinOddKKSeventhInwardData.row3 m l else table (oddCharge b) (m-b) l

/-- The charge-3 seventh triangle, charge-5 sixth triangle, and
charge≥7 fifth triangle cover all the requested incidences, not a
rectangular table whose unmeasured corners might be zero-filled. -/
theorem original {m l b:ℕ} (depth:m+l≤7) (channel:b≤m) (old:Archive (oddCharge b)):
    spectrum (oddCharge b) (m-b) l=resolved m l b:=by
  by_cases z:b=0
  · subst b
    rw [resolved,if_pos rfl,Nat.sub_zero]
    have p:oddCharge 0=3:=by norm_num [oddCharge]
    rw [p] at old ⊢
    exact MellinOddKKSeventhInwardCharge3.complete (MellinOddKKSixthAnchorRecovery.small old) m l depth
  · rw [resolved,if_neg z]
    by_cases one:b=1
    · subst b
      have p:oddCharge 1=5:=by norm_num [oddCharge]
      rw [p] at old ⊢
      exact MellinOddKKSixthFullCharge5.actual old _ _ (by omega)
    · rw [MellinOddKKSixthTriangle.lower _ _ _ (by omega)]
      exact old.lower _ _ (by omega)

theorem physical {m l b:ℕ} (depth:m+l≤7) (channel:b≤m) (old:Archive (oddCharge b))
    {A:ℕ→ℕ→ℕ→ℝ} (W:Inputs 7 A):
    A b (m-b) l=(gravity b:ℝ)*(resolved m l b:ℝ):=by
  have hp:1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
  rw [MellinOddKKFiniteTwistWardUnits.finite hp (W b (by omega)) (m-b) l (by omega),
    original depth channel old]

def momentum (m b:ℕ):ℚ:=(2*(b:ℚ)+4)/(2*m+4)
/-- A spin-dependent detector is applied *after* recovery; its values
need not have bounded sign or come from a polynomial on the lattice. -/
theorem detector {m l:ℕ} (depth:m+l≤7) (old:∀b,b≤m→Archive (oddCharge b))
    {A:ℕ→ℕ→ℕ→ℝ} (W:Inputs 7 A) (F:ℕ→ℝ→ℝ):
    (∑b∈range (m+1), A b (m-b) l*F (2*l) (momentum m b:ℝ))=
    ∑b∈range (m+1),(gravity b*resolved m l b:ℚ)*F (2*l) (momentum m b:ℝ):=by
  apply sum_congr rfl;intro b hb
  have le:b≤m:=by have:=mem_range.mp hb;omega
  rw [physical depth le (old b le) W, Rat.cast_mul]

theorem labels:
    (∑m∈range 8,(8-m))=36 ∧ (∑m∈range 8,(8-m)*(m+1))=120:=by decide +kernel
#print axioms original
#print axioms physical
end AdS4CFT3.MellinOddKKFiniteTwistSpinWedge
