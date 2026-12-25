import AdS4CFT3.D4FluxActualScalarNullBidegreeCount
import AdS4CFT3.D4FluxActualCurlExtremalFirstCharge

/-! # True central Hopf parity of all homogeneous exterior polynomial fields

The actual null scalar exponents split into positive and
negative bidegrees. Their charge and total degree differ
by twice the negative degree. Each actual covector weight
is odd, so total form charge and total polynomial-plus-form
degree have identical parity. Consequently the true k=2
deck action on any homogeneous grade-p polynomial field
of degree n is the single character n+p. This gives exact
full/zero selection of any actual homogeneous constrained
submodule at k=2, and the trivial full selection at k=1,
without a representation table.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
namespace AdS4CFT3.D4FluxActualFormCentralDeckParity
open D4FluxAmbientFormOscillator (Axis euler degree)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (S)
open D4FluxActualNullCoframeTransform (nullTensorBasis)
open D4FluxActualNullFormBasisCharge (polynomialWeight exteriorWeight tensorWeight)
open D4FluxActualScalarNullBidegreeCount (split degree_split weight_split)
open D4FluxActualCurlExtremalFirstCharge (exterior_parity)
open D4FluxActualSignedChargeDecomposition (euler_support grade_support)
open D4FluxActualFormCircleCharacter (circle phase angle actual_deck_character deck_phase_iff)
open D4FluxActualFiniteChargeSubspaceDecomposition (deck deck_mem)

theorem polynomial_parity (e:Axis→₀ℕ):(2:ℤ)∣polynomialWeight e-(e.degree:ℤ):=by
  rw [weight_split,degree_split,Nat.cast_add]
  refine ⟨-((split e).2.degree:ℤ),?_⟩
  ring
theorem tensor_parity (e:Axis→₀ℕ) (s:S):(2:ℤ)∣tensorWeight e s-(e.degree:ℤ)-(s.card:ℤ):=by
  obtain ⟨a,A⟩:=polynomial_parity e
  obtain ⟨b,B⟩:=exterior_parity s
  refine ⟨a+b,?_⟩
  unfold tensorWeight
  omega
theorem two_circle {n p:ℕ} {T:Form}
    (he:euler actual T=(n:ℂ) • T) (hd:degree actual T=(p:ℂ) • T):
    circle (angle 2) T=phase ((n:ℤ)+p) (angle 2) • T:=by
  apply (actual_deck_character (by decide:0<2) _ _).mpr
  intro i hi
  have N:=euler_support (n:=n) he hi
  have P:=grade_support (p:=p) hd hi
  have H:=tensor_parity i.1 i.2
  rw [N,P] at H
  change (2:ℤ)∣tensorWeight i.1 i.2-((n:ℤ)+p)
  simpa only [Int.sub_sub] using H
theorem one_circle (m:ℤ) (T:Form):circle (angle 1) T=phase m (angle 1) • T:=by
  exact (actual_deck_character (by decide:0<1) _ _).mpr (fun i _=>one_dvd _)
theorem deck_one (M:Submodule ℂ Form) (m:ℤ):deck M 1 m=M:=by
  apply le_antisymm inf_le_left
  intro T hT
  exact (deck_mem _ _ _ _).mpr ⟨hT,one_circle m T⟩
theorem deck_two (M:Submodule ℂ Form) (n p:ℕ) (m:ℤ)
    (H:∀T∈M,euler actual T=(n:ℂ) • T∧degree actual T=(p:ℂ) • T):
    deck M 2 m=if (2:ℤ)∣(n:ℤ)+p-m then M else ⊥:=by
  by_cases Q:(2:ℤ)∣(n:ℤ)+p-m
  · rw [if_pos Q]
    apply le_antisymm inf_le_left
    intro T hT
    have E:=two_circle (H T hT).1 (H T hT).2
    rw [(deck_phase_iff (by decide:0<2) _ _).mpr Q] at E
    exact (deck_mem _ _ _ _).mpr ⟨hT,E⟩
  · rw [if_neg Q]
    apply (Submodule.eq_bot_iff _).mpr
    intro T hT
    by_contra N
    obtain ⟨A,B⟩:=(deck_mem _ _ _ _).mp hT
    have E:=two_circle (H T A).1 (H T A).2
    rw [E] at B
    apply Q
    apply (deck_phase_iff (by decide:0<2) _ _).mp
    have F:(phase ((n:ℤ)+p) (angle 2)-phase m (angle 2)) • T=0:=by
      calc
        _=phase ((n:ℤ)+p) (angle 2) • T-phase m (angle 2) • T:=sub_smul _ _ _
        _=0:=sub_eq_zero.mpr B
    exact sub_eq_zero.mp ((smul_eq_zero.mp F).resolve_right N)
theorem circle_center {k n p:ℕ} (hk:0<k) (hK:k≤2) {T:Form}
    (he:euler actual T=(n:ℂ) • T) (hd:degree actual T=(p:ℂ) • T):
    circle (angle k) T=phase ((n:ℤ)+p) (angle k) • T:=by
  have K:k=1∨k=2:=by omega
  rcases K with rfl|rfl
  · exact one_circle _ T
  · exact two_circle he hd
theorem deck_center (M:Submodule ℂ Form) {k:ℕ} (hk:0<k) (hK:k≤2) (n p:ℕ) (m:ℤ)
    (H:∀T∈M,euler actual T=(n:ℂ) • T∧degree actual T=(p:ℂ) • T):
    deck M k m=if (k:ℤ)∣(n:ℤ)+p-m then M else ⊥:=by
  have K:k=1∨k=2:=by omega
  rcases K with rfl|rfl
  · simp only [deck_one,Nat.cast_one,one_dvd,if_true]
  · exact deck_two M n p m H
end D4FluxActualFormCentralDeckParity
#print axioms AdS4CFT3.D4FluxActualFormCentralDeckParity.deck_two
