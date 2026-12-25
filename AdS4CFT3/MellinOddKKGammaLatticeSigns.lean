import AdS4CFT3.MellinOddKKConnectedGammaObstruction
import AdS4CFT3.MellinOddKKFiniteGammaSpin0
import AdS4CFT3.MellinOddKKFiniteGammaSpin2
import AdS4CFT3.MellinOddKKFiniteGammaSpin4
import AdS4CFT3.MellinOddKKFiniteGammaSpin6
/-!
# Complete physical charge/sign diagram of the Gamma determinants

The large-charge exclusion is strengthened to *every* physical odd
charge in the indicated finite spin band. The translation-insensitive
invariant is not sign-definite: for J=0 its sign flips between p=7
and p=9; for J=2 and its next candidate J=4 it flips between 5 and 7.
No physical lattice point lies at the crossing.
-/
namespace AdS4CFT3.MellinOddKKGammaLatticeSigns
open MellinOddKKFiniteGammaArithmetic (finiteDisc rawAt cumul k1 k2 k3 k4)
open MellinOddKKConnectedGammaObstruction (K Covers subcover)
open MellinOddKKConnectedGammaTangent (disc forbid_three forbid_four)
open MellinOddKKChargeValuation (oddCharge)
noncomputable section
theorem at_charge {q l:ℕ} (q0:1≤q) (q4:q≤4) (d:q+l≤6) (src:Covers q l) (b:ℕ) :
    K l q b=(cumul (rawAt (oddCharge b) l) q:ℝ) := by
  unfold K
  rw [MellinOddKKConnectedRadialClosure.observed d (src b)]
  exact (MellinOddKKFiniteGammaArithmetic.cast_cumul _ q0 q4).symm

theorem ordinary_eq {l:ℕ} (d:3+l≤6) (src:Covers 3 l) (b:ℕ) :
    disc 1 2 (K l 1 b) (K l 2 b) (K l 3 b)=(finiteDisc 3 l (oddCharge b):ℝ) := by
  rw [at_charge (q:=1) (by decide) (by decide) (by omega) (subcover src (by decide)),
    at_charge (q:=2) (by decide) (by decide) (by omega) (subcover src (by decide)),
    at_charge (q:=3) (by decide) (by decide) d src]
  simp [disc,finiteDisc,cumul]
theorem translated_eq {l:ℕ} (d:4+l≤6) (src:Covers 4 l) (b:ℕ) :
    disc 2 3 (K l 2 b) (K l 3 b) (K l 4 b)=(finiteDisc 4 l (oddCharge b):ℝ) := by
  rw [at_charge (q:=2) (by decide) (by decide) (by omega) (subcover src (by decide)),
    at_charge (q:=3) (by decide) (by decide) (by omega) (subcover src (by decide)),
    at_charge (q:=4) (by decide) (by decide) d src]
  simp [disc,finiteDisc,cumul]

def flipIndex (l:ℕ):ℕ:=if l=0 then 3 else 2

theorem first_negative {l:ℕ} (d:l≤3) (b:ℕ) : finiteDisc 3 l (oddCharge b)<0 := by
  have lo:3≤oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
  interval_cases l
  · exact MellinOddKKFiniteGammaSpin0.unshifted_tail lo
  · exact MellinOddKKFiniteGammaSpin2.unshifted_tail lo
  · exact MellinOddKKFiniteGammaSpin4.unshifted_tail lo
  · exact MellinOddKKFiniteGammaSpin6.unshifted_tail lo

theorem flip {l b:ℕ} (d:l≤2) :
    (b<flipIndex l→finiteDisc 4 l (oddCharge b)<0) ∧
    (flipIndex l≤b→0<finiteDisc 4 l (oddCharge b)) := by
  interval_cases l
  · constructor
    · exact MellinOddKKFiniteGammaSpin0.translated_low
    · intro h;have lo:3≤b:=h;apply MellinOddKKFiniteGammaSpin0.translated_tail
      unfold oddCharge;exact_mod_cast (show 9≤2*b+3 by omega)
  · constructor
    · exact MellinOddKKFiniteGammaSpin2.translated_low
    · intro h;have lo:2≤b:=h;apply MellinOddKKFiniteGammaSpin2.translated_tail
      unfold oddCharge;exact_mod_cast (show 7≤2*b+3 by omega)
  · constructor
    · exact MellinOddKKFiniteGammaSpin4.translated_low
    · intro h;have lo:2≤b:=h;apply MellinOddKKFiniteGammaSpin4.translated_tail
      unfold oddCharge;exact_mod_cast (show 7≤2*b+3 by omega)

theorem exclude_ordinary {l:ℕ} (d:3+l≤6) (src:Covers 3 l) (b:ℕ) :
    ¬∃k t:ℝ,K l 1 b=k*t ∧ K l 2 b=k*t^2 ∧ K l 3 b=2*k*t^3 := by
  apply forbid_three;rw [ordinary_eq d src]
  exact_mod_cast (first_negative (l:=l) (by omega) b).ne

theorem exclude_translated {l:ℕ} (d:4+l≤6) (src:Covers 4 l) (b:ℕ) :
    ¬∃k t:ℝ,K l 2 b=k*t^2 ∧ K l 3 b=2*k*t^3 ∧ K l 4 b=6*k*t^4 := by
  apply forbid_four;rw [translated_eq d src]
  have S:=flip (l:=l) (b:=b) (by omega)
  rcases lt_or_ge b (flipIndex l) with h|h
  · exact_mod_cast (S.1 h).ne
  · exact_mod_cast (S.2 h).ne'
#print axioms exclude_translated
end
end AdS4CFT3.MellinOddKKGammaLatticeSigns
