import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring
/-! # Polynomial color-difference operators, without an excluded diagonal
For the type-A spherical presentation of the k=1 protected algebra
(Gaiotto–Abajian, arXiv:2004.13810 §2.1.3), construction of the
polynomial representation starts with (1−s_ij)/(x_i−x_j). The
numerator is proved divisible as a polynomial before any division;
the diagonal x_i=x_j is not excised. The parameter is kept symbolic.
This file does not identify a physical mass or assert mirror duality. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
abbrev Wave (N:ℕ):=MvPolynomial (Fin N) ℂ
def exchange (i j:Fin N):Wave N→ₐ[ℂ]Wave N:=MvPolynomial.rename (Equiv.swap i j)
def separation (i j:Fin N):Wave N:=X i-X j

theorem swap_twice (i j:Fin N)(P:Wave N):exchange i j (exchange i j P)=P:=by
  rw [exchange,MvPolynomial.rename_rename]
  have eq:(Equiv.swap i j:Fin N→Fin N) ∘ Equiv.swap i j=id:=by funext k;simp
  rw [eq,MvPolynomial.rename_id];rfl

theorem swap_same (i:Fin N)(P:Wave N):exchange i i P=P:=by
  simp [exchange]
theorem swap_pair_symmetric (i j:Fin N):exchange i j=exchange j i:=by rw [exchange,exchange,Equiv.swap_comm i j]

def coordinateJump (i j a:Fin N):ℂ:=
  if i=j then 0 else if a=i then 1 else if a=j then -1 else 0

theorem coordinate_factor (i j a:Fin N):X a-exchange i j (X a)=separation i j*C (coordinateJump i j a):=by
  by_cases e:i=j
  · subst j;simp [swap_same,separation,coordinateJump]
  · by_cases ai:a=i
    · subst a;simp [exchange,Equiv.swap_apply_left,separation,coordinateJump,e]
    · by_cases aj:a=j
      · subst a;simp [exchange,Equiv.swap_apply_right,separation,coordinateJump,e,ai]
      · simp [exchange,Equiv.swap_apply_of_ne_of_ne ai aj,separation,coordinateJump,e,ai,aj]

theorem exchange_difference_divisible (i j:Fin N)(P:Wave N):separation i j∣P-exchange i j P:=by
  induction P using MvPolynomial.induction_on with
  | C a=>rw [show exchange i j (C a)=C a from (exchange i j).commutes _];simp
  | add P Q p q=>
    obtain ⟨p',hp⟩:=p;obtain ⟨q',hq⟩:=q
    use p'+q';rw [map_add,mul_add,←hp,←hq];ring
  | mul_X P a p=>
    obtain ⟨p',hp⟩:=p
    use p'*(X a)+(exchange i j P)*C (coordinateJump i j a)
    rw [map_mul,mul_add,←mul_assoc,←hp,show separation i j*(exchange i j P*C (coordinateJump i j a))=
      exchange i j P*(separation i j*C (coordinateJump i j a)) by ring,←coordinate_factor];ring

def divided (i j:Fin N)(P:Wave N):Wave N:=
  if i=j then 0 else Classical.choose (exchange_difference_divisible i j P)

theorem divisible_identity (i j:Fin N)(P:Wave N):
    separation i j*divided i j P=P-exchange i j P:=by
  by_cases e:i=j
  · subst j;simp [divided,separation,swap_same]
  · rw [divided,if_neg e];exact (Classical.choose_spec (exchange_difference_divisible i j P)).symm

theorem separation_ne {i j:Fin N}(e:i≠j):separation i j≠0:=sub_ne_zero.mpr (MvPolynomial.X_injective.ne e)

theorem divided_add (i j:Fin N)(P Q:Wave N):divided i j (P+Q)=divided i j P+divided i j Q:=by
  by_cases e:i=j
  · subst j;simp [divided]
  · apply mul_left_cancel₀ (separation_ne e)
    rw [divisible_identity,mul_add,divisible_identity,divisible_identity,map_add];ring

theorem divided_smul (i j:Fin N)(c:ℂ)(P:Wave N):divided i j (c • P)=c • divided i j P:=by
  by_cases e:i=j
  · subst j;simp [divided]
  · apply mul_left_cancel₀ (separation_ne e)
    rw [divisible_identity,mul_smul_comm,divisible_identity,map_smul,smul_sub]

def delta (i j:Fin N):Wave N→ₗ[ℂ]Wave N where
  toFun:=divided i j
  map_add':=divided_add i j
  map_smul':=divided_smul i j

theorem delta_generator (i j a:Fin N):delta i j (X a)=C (coordinateJump i j a):=by
  by_cases e:i=j
  · subst j;simp [delta,divided,coordinateJump]
  · apply mul_left_cancel₀ (separation_ne e)
    exact (divisible_identity _ _ _).trans (coordinate_factor _ _ _)

theorem delta_twisted_product (i j:Fin N)(P Q:Wave N):
    delta i j (P*Q)=P*delta i j Q+delta i j P*exchange i j Q:=by
  by_cases e:i=j
  · subst j;simp [delta,divided]
  · apply mul_left_cancel₀ (separation_ne e)
    change separation i j*divided i j (P*Q)=separation i j*(P*divided i j Q+divided i j P*exchange i j Q)
    rw [divisible_identity,map_mul,mul_add,←mul_assoc (separation i j),mul_comm (separation i j) P,
      mul_assoc P,divisible_identity,←mul_assoc (separation i j),divisible_identity];ring

theorem delta_neg_on_reverse (i j:Fin N)(P:Wave N):delta j i P= -delta i j P:=by
  by_cases e:i=j
  · subst j;simp [delta,divided]
  · apply mul_left_cancel₀ (separation_ne e)
    have neg:separation i j= -separation j i:=by unfold separation;ring
    change separation i j*divided j i P=separation i j*(-divided i j P)
    rw [mul_neg,divisible_identity,neg,neg_mul,divisible_identity,swap_pair_symmetric j i]

theorem annihilates_symmetric (i j:Fin N)(P:Wave N)(inv:exchange i j P=P):
    delta i j P=0:=by
  by_cases e:i=j
  · subst j;simp [delta,divided]
  · apply mul_left_cancel₀ (separation_ne e)
    change separation i j*divided i j P=separation i j*0
    rw [divisible_identity,inv,sub_self,mul_zero]

#print axioms divisible_identity
#print axioms delta_twisted_product
end AdS4CFT3.M2DunklFinite

