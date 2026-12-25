import AdS4CFT3.D4CollectiveColorOrder
import AdS4CFT3.D4CollectiveCharacter

/-! # The explicit finite-color obstruction to naive all-occupation matching

At flux N the wrapped-brane orbit contains some nonzero collective
states with q>N fermionic occupations. The q-fold pure scalar
replacement of any *one* N-color determinant vanishes identically
there. We list every such (N,q) and its bulk dimension, including
the N=2 quartet. A linear span of independently polarized marker
measurements or extension to singular backgrounds cannot fix the
mismatch. This is **not** a failure of AdS/CFT: nonlinear Ward terms,
operators with derivatives or different field content, or the
interpretation of the collective truncation, lie beyond that ansatz. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveRankObstruction
open D4CollectiveColorOrder (Mat mixed)
open D4CollectiveCharacter (occupations)
def missing (N : ℕ) (q : Fin 7) : ℕ := if N<q.val then occupations N q else 0

theorem at_two : missing 2 = ![0,0,0,4,0,0,0] := by
  funext q; fin_cases q <;> simp [missing,D4CollectiveCharacter.small_flux]

theorem at_three : missing 3 = ![0,0,0,0,12,0,0] := by
  funext q; fin_cases q <;> simp [missing,D4CollectiveCharacter.small_flux]

theorem at_four : missing 4 = ![0,0,0,0,0,12,1] := by
  funext q; fin_cases q <;> simp [missing,D4CollectiveCharacter.small_flux]

theorem at_five : missing 5 = ![0,0,0,0,0,0,4] := by
  funext q; fin_cases q <;> norm_num [missing,D4CollectiveCharacter.shell_six,Nat.choose]

theorem no_other {N : ℕ} (h : N≤1 ∨ 6≤N) : missing N=0 := by
  rcases h with h|h
  · interval_cases N <;> funext q <;> fin_cases q <;>
      simp [missing,D4CollectiveCharacter.small_flux]
  · funext q; change (if N<q.val then _ else 0)=0
    have t : ¬ N<q.val := by have e:=q.isLt; omega
    simp [t]

theorem exact_list (N : ℕ) (q : Fin 7) :
    0<missing N q ↔ (N=2 ∧ q=3) ∨ (N=3 ∧ q=4) ∨
      (N=4 ∧ q=5) ∨ (N=4 ∧ q=6) ∨ (N=5 ∧ q=6) := by
  by_cases high : 6≤N
  · rw [no_other (Or.inr high)]
    simp only [Pi.zero_apply,lt_self_iff_false,false_iff]
    omega
  · have bound : N≤5 := by omega
    interval_cases N <;> fin_cases q <;>
      norm_num [no_other (N:=0) (Or.inl (by decide)),
        no_other (N:=1) (Or.inl (by decide)),at_two,at_three,at_four,at_five]

/-- Deliberately generous generator class: an arbitrary experiment
may choose its base color matrix and q marks pointwise. A no-go for
its span also applies after restricting to physical field pencils,
taking fixed flavor coefficients or linearly combining polarizations. -/
def generators (E : Type*) (N q : ℕ) : Set (E→ℂ) :=
  {f | ∃ (Z : E→Mat N) (U : E→Fin q→Mat N),∀ e,f e=mixed (Z e) (U e)}

def pure (E : Type*) (N q : ℕ) := Submodule.span ℂ (generators E N q)

theorem pure_vanishes (E : Type*) {N q : ℕ} (h : N<q) : pure E N q=⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  rintro f ⟨Z,U,eq⟩
  apply (Submodule.mem_bot ℂ).mpr
  funext e; rw [eq,D4CollectiveColorOrder.order_obstruction h];rfl

theorem boundary_has_no_states (E : Type*) {N q : ℕ} (h : N<q) :
    Module.finrank ℂ (pure E N q)=0 := by rw [pure_vanishes E h,finrank_bot]

theorem mismatch (E : Type*) {N : ℕ} {q : Fin 7} (h : 0<missing N q) :
    Module.finrank ℂ (pure E N q.val)<occupations N q := by
  unfold missing at h
  split_ifs at h with e
  · rw [boundary_has_no_states E e]; exact h
  · omega

theorem no_linear_dictionary (E V : Type*) [AddCommGroup V] [Module ℂ V]
    {N : ℕ} {q : Fin 7} (bulk : Module.finrank ℂ V=occupations N q)
    (h : 0<missing N q) : IsEmpty (V ≃ₗ[ℂ] pure E N q.val) := by
  constructor; intro f
  have wrong:=mismatch E h
  rw [← bulk,f.finrank_eq] at wrong
  exact (lt_irrefl _ wrong)

theorem first_failure (E : Type*) :
    Module.finrank ℂ (pure E 2 3)=0 ∧ occupations 2 3=4 := by
  exact ⟨boundary_has_no_states E (by decide),by simp [D4CollectiveCharacter.small_flux]⟩

end AdS4CFT3.D4CollectiveRankObstruction
#print axioms AdS4CFT3.D4CollectiveRankObstruction.exact_list
#print axioms AdS4CFT3.D4CollectiveRankObstruction.no_linear_dictionary
