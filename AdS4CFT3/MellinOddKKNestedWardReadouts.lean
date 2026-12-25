import Mathlib.Tactic
/-!
# Overlapping odd-KK Ward experiments at successively shifted charges

The data at one external charge form a triangle in (radial level,
half-spin). The fixed-shell optical experiment of depth D consumes the
triangles of depths D,D−1,…,0 at the successive charges. Sliding the
experiment by one charge does not cost another entire experiment.

This counts constraints in the union of the specified raw windows.
It does not assert that these are information-theoretically necessary
for every other experimental reconstruction.
-/
namespace AdS4CFT3.MellinOddKKNestedWardReadouts
open Finset
abbrev Equation := ℕ → ℕ → ℕ → Prop

/-- E k q l is the actual raw, undivided Ward equation at external
charge index k, radial level q and physical spin 2l. -/
def Triangle (E : Equation) (k d : ℕ) : Prop :=
  ∀ q l, q+l≤d → E k q l

def Sweep (E : Equation) (d b : ℕ) : Prop :=
  ∀ j : Fin (d+1), Triangle E (b+(d-j.val)) j.val

theorem shrink {E : Equation} {k n m : ℕ} (le : n≤m)
    (large : Triangle E k m) : Triangle E k n :=
  fun q l h => large q l (h.trans le)

theorem head {E : Equation} {d b : ℕ} (s : Sweep E d b) :
    Triangle E b d := by
  simpa only [Nat.sub_self,Nat.add_zero] using s ⟨d,by omega⟩

/-- A new full triangle on the left restores the previous experiment.
All shared charges use one additional level available in the right
experiment; they are not measured again. -/
theorem previous {E : Equation} {d b : ℕ}
    (extra : Triangle E b d) (next : Sweep E d (b+1)) : Sweep E d b := by
  intro j
  by_cases last : j.val=d
  · rw [last,Nat.sub_self,Nat.add_zero]
    exact extra
  · have narrower : j.val<d := by have:=j.isLt;omega
    have got:=next ⟨j.val+1,by omega⟩
    change Triangle E (b+1+(d-(j.val+1))) (j.val+1) at got
    rw [show b+1+(d-(j.val+1))=b+(d-j.val) by omega] at got
    exact shrink (Nat.le_succ _) got

/-- Exact description of the union, not just one sufficient bound.
After any number of shifts only the last taper and the unshared full
triangles to its left have to be kept. -/
theorem consecutive (E : Equation) (d b s : ℕ) :
    (∀ t, t≤s → Sweep E d (b+t)) ↔
    (∀ t, t<s → Triangle E (b+t) d) ∧ Sweep E d (b+s) := by
  constructor
  · intro all
    exact ⟨fun t lt => head (all t lt.le),all s le_rfl⟩
  · induction s with
    | zero =>
      rintro ⟨_,last⟩ t ht
      obtain rfl:t=0:=by omega
      exact last
    | succ n ih =>
      rintro ⟨strips,last⟩ t ht
      by_cases endt:t=n+1
      · simpa only [endt] using last
      · apply ih ⟨fun i hi => strips i (by omega),?_⟩ t (by omega)
        apply previous (strips n (by omega))
        simpa only [Nat.add_assoc] using last

def triangleCount : ℕ → ℕ
  | 0 => 1
  | d+1 => triangleCount d+(d+2)

def sweepCount : ℕ → ℕ
  | 0 => 1
  | d+1 => sweepCount d+triangleCount (d+1)

/-- Adding a shell adds exactly one cell for each possible radial
label: (0,d+1),…,(d+1,0). -/
theorem triangle_formula (d : ℕ) : triangleCount d = (d+2).choose 2 := by
  induction d with
  | zero => decide
  | succ n ih => rw [triangleCount,ih];simp [Nat.choose_succ_succ];omega

theorem taper_formula (d : ℕ) : sweepCount d = (d+3).choose 3 := by
  induction d with
  | zero => decide
  | succ n ih =>
    rw [sweepCount,ih,triangle_formula]
    change (n+3).choose 3+(n+3).choose 2=(n+3+1).choose (2+1)
    exact (Nat.add_comm _ _).trans (Nat.choose_succ_succ' (n+3) 2).symm

/-- One sweep plus s more consecutive readouts; no charge shared by
a left strip and the final tapered experiment. -/
def distinct (d s : ℕ) : ℕ := sweepCount d+s*triangleCount d
theorem sixth_cost (s : ℕ) : distinct 6 s=84+28*s := by
  unfold distinct
  rw [show sweepCount 6=84 by decide,show triangleCount 6=28 by decide,Nat.mul_comm]
theorem neighboring : distinct 6 1=112 ∧ 2*sweepCount 6=168 := by decide

/-- The inequalities transfer to the actual readings, not to fits:
calibration is required at both windows and no other charges. -/
theorem sixth_bracket {E : Equation} {b : ℕ} {observed calibrated : ℕ → ℝ}
    (left : Triangle E b 6) (right : Sweep E 6 (b+1))
    (identify : ∀ k, Sweep E 6 k → observed k=calibrated k)
    (bulk :
      ((b:ℝ)+7)*calibrated (b+1)-((b:ℝ)+6)*calibrated b<125520/1001 ∧
      125520/1001<calibrated b-2171280/(1001*((b:ℝ)+6)) ∧
      calibrated (b+1)<calibrated b) :
    ((b:ℝ)+7)*observed (b+1)-((b:ℝ)+6)*observed b<125520/1001 ∧
    125520/1001<observed b-2171280/(1001*((b:ℝ)+6)) ∧
    observed (b+1)<observed b := by
  rwa [identify b (previous left right), identify (b+1) right]
#print axioms consecutive
#print axioms sixth_bracket
end AdS4CFT3.MellinOddKKNestedWardReadouts
