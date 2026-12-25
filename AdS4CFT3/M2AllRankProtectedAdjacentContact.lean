import AdS4CFT3.M2AllRankLocalizedOrdered
import Mathlib.Algebra.BigOperators.Ring.Finset
/-!
# Actual adjacent-station quantum contact in the localized k=1 model

Exchange two neighboring stations, carrying their original physical
polarizations along. Each cross contraction jumps by its color-gap
independent symplectic flavor bracket; every other contraction is
unchanged. This calculation uses the actual finite-N ordered kernel,
not the positive Haar or classical trace polynomial pairing.
-/
noncomputable section
open scoped Classical
open Finset
open AdS4CFT3.M2FIRankTwo.Ordered
namespace AdS4CFT3.M2AllRankOrdered
variable {N r n:ℕ}

def exchangeNetwork (A B:Fin r) (S:TraceNetwork r n):TraceNetwork r n where
  site:=Equiv.swap A B ∘ S.site
  loop:=S.loop
  localCycle i:=congrArg (Equiv.swap A B) (S.localCycle i)

def exchangeSpinors (A B:Fin r) (y:Fin r→Spinor):Fin r→Spinor:=
  y ∘ Equiv.swap A B

def crossContact (y:Fin r→Spinor) (A B s t:Fin r):ℂ:=
  if (s=A ∧ t=B) ∨ (s=B ∧ t=A) then flavor (y A) (y B) else 0

lemma forward_contact_jump (x:Fin N→ℝ) (a b:Fin N):
    (forward x a b:ℂ)+(forward x b a:ℂ)=2:=by
  have E:forward x a b+forward x b a=2:=by
    simp only [forward,show (x b-x a)/2= -((x a-x b)/2) by ring,Real.tanh_neg]
    ring
  exact_mod_cast E

lemma exchanged_polarization (A B s:Fin r) (y:Fin r→Spinor):
    exchangeSpinors A B y (Equiv.swap A B s)=y s:=by
  simp [exchangeSpinors]

lemma swapped_adjacent_order (A B s t:Fin r)
    (adj:B.val=A.val+1) (nocross:¬((s=A ∧ t=B) ∨ (s=B ∧ t=A))):
    (Equiv.swap A B s < Equiv.swap A B t ↔ s < t):=by
  have AB:A≠B:=by intro H; rw [H] at adj; omega
  by_cases sA:s=A
  · subst s
    by_cases tA:t=A
    · subst t; simp
    · have tB:t≠B:=fun H=>nocross (Or.inl ⟨rfl,H⟩)
      rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne tA tB]
      have h₁:t.val≠A.val:=fun H=>tA (Fin.ext H)
      have h₂:t.val≠B.val:=fun H=>tB (Fin.ext H)
      change B.val<t.val↔A.val<t.val
      omega
  · by_cases sB:s=B
    · subst s
      by_cases tB:t=B
      · subst t; simp
      · have tA:t≠A:=fun H=>nocross (Or.inr ⟨rfl,H⟩)
        rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne tA tB]
        have h₁:t.val≠A.val:=fun H=>tA (Fin.ext H)
        have h₂:t.val≠B.val:=fun H=>tB (Fin.ext H)
        change A.val<t.val↔B.val<t.val
        omega
    · rw [Equiv.swap_apply_of_ne_of_ne sA sB]
      have h₁:s.val≠A.val:=fun H=>sA (Fin.ext H)
      have h₂:s.val≠B.val:=fun H=>sB (Fin.ext H)
      by_cases tA:t=A
      · subst t
        rw [Equiv.swap_apply_left]
        change s.val<B.val↔s.val<A.val
        omega
      · by_cases tB:t=B
        · subst t
          rw [Equiv.swap_apply_right]
          change s.val<A.val↔s.val<B.val
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne tA tB]

theorem actual_adjacent_kernel_contact (x:Fin N→ℝ) (y:Fin r→Spinor)
    (A B s t:Fin r) (adj:B.val=A.val+1) (a b:Fin N):
    kernel x y s t a b=
      kernel x (exchangeSpinors A B y) (Equiv.swap A B s) (Equiv.swap A B t) a b+
        crossContact y A B s t:=by
  have AB:A<B:=by change A.val<B.val; omega
  have BA:¬B<A:=not_lt_of_ge AB.le
  unfold kernel crossContact
  simp only [exchanged_polarization]
  by_cases H:(s=A ∧ t=B) ∨ (s=B ∧ t=A)
  · rw [ite_eq_left H]
    have E:flavor (y B) (y A)=-flavor (y A) (y B):=by unfold flavor; ring
    rcases H with ⟨hs,ht⟩ | ⟨hs,ht⟩
    · subst s; subst t
      simp only [Equiv.swap_apply_left,Equiv.swap_apply_right,AB,BA,ite_true,ite_false,E]
      have F:=forward_contact_jump x a b
      linear_combination (flavor (y A) (y B)/2)*F
    · subst s; subst t
      simp only [Equiv.swap_apply_left,Equiv.swap_apply_right,AB,BA,ite_true,ite_false,E]
      have F:=forward_contact_jump x a b
      linear_combination (flavor (y A) (y B)/2)*F
  · rw [ite_eq_right H]
    have K:=swapped_adjacent_order A B s t adj H
    have L:=swapped_adjacent_order A B t s adj (by
      rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
      · exact H (Or.inr ⟨h₂,h₁⟩)
      · exact H (Or.inl ⟨h₂,h₁⟩))
    rw [add_zero]
    by_cases ST:s<t
    · rw [ite_eq_left ST,ite_eq_left (K.mpr ST)]
    · rw [ite_eq_right ST,ite_eq_right (not_iff_not.mpr K |>.mpr ST)]
      by_cases TS:t<s
      · rw [ite_eq_left TS,ite_eq_left (L.mpr TS)]
      · rw [ite_eq_right TS,ite_eq_right (not_iff_not.mpr L |>.mpr TS)]

end AdS4CFT3.M2AllRankOrdered
