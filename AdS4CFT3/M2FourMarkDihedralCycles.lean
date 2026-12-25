import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
/-! # Polarized Gaussian four-cycle enumeration, with no eight-slot brute force
In the fourth trace power there are 4! genuine ordered words on four
distinct marks. Rotation chooses a starting point and reversal chooses
one of the two directions of an unoriented cycle; there are precisely
three cycles. This is a certified bijection between 24 four-letter
words and 3×2×4, not enumeration of all permutations of eight fields. -/
namespace AdS4CFT3.M2FourMarks
open Finset
abbrev Site:=Fin 4
abbrev Route:=Fin 3×Bool×Site

def shape (s:Fin 3):Equiv.Perm Site:=![Equiv.refl _,Equiv.swap 2 3,Equiv.swap 1 2] s
def flip (b:Bool):Equiv.Perm Site:=if b then Equiv.neg _ else Equiv.refl _
def tour (t:Route):Equiv.Perm Site:=(flip t.2.1).trans ((Equiv.addLeft t.2.2).trans (shape t.1))
def fourCode (e:Equiv.Perm Site):Site×Site×Site×Site:=(e 0,e 1,e 2,e 3)

set_option maxRecDepth 10000 in
private theorem distinguish:∀a b:Route,fourCode (tour a)=fourCode (tour b)→a=b:=by decide

theorem tours_biject:Function.Bijective tour:=by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b eq;exact distinguish a b (congrArg fourCode eq)
  · simp [Route,Site,Fintype.card_perm,Nat.factorial]

noncomputable def tourEquiv:Route≃Equiv.Perm Site:=Equiv.ofBijective _ tours_biject

def ringProduct {R:Type*}[CommMonoid R](K:Site→Site→R)(w:Site→Site):R:=∏i:Site,K (w i) (w (i+1))

theorem shift_product {R:Type*}[CommMonoid R](K:Site→Site→R)(w:Site→Site)(j:Site):
    ringProduct K (fun i=>w (j+i))=ringProduct K w:=by
  have h(i:Site):j+(i+1)=(j+i)+1:=by abel
  simp only [ringProduct,h]
  exact Equiv.prod_comp (Equiv.addLeft j) (fun i:Site=>K (w i) (w (i+1)))

theorem reverse_product {R:Type*}[CommMonoid R](K:Site→Site→R)(w:Site→Site)(j:Site):
    ringProduct K (fun i=>w (j+ -i))=ringProduct (fun i l=>K l i) w:=by
  let e:Equiv.Perm Site:=(Equiv.neg Site).trans (Equiv.addLeft (j-1))
  have a(i:Site):e i=j+ -(i+1):=by change (j-1)+ -i=_;abel
  have b(i:Site):e i+1=j+ -i:=by change ((j-1)+ -i)+1=_;abel
  have h:=(Equiv.prod_comp e (fun i:Site=>K (w (i+1)) (w i)))
  simpa only [Function.comp_def,b,a,ringProduct] using h

theorem all_permutation_cycles {R:Type*}[CommSemiring R](K:Site→Site→R):
    (∑σ:Equiv.Perm Site,ringProduct K σ)=
      4*(∑s:Fin 3,(ringProduct K (shape s)+ringProduct (fun i j=>K j i) (shape s))):=by
  rw [←tourEquiv.sum_comp (fun σ=>ringProduct K σ),Fintype.sum_prod_type]
  have h(s:Fin 3): (∑t:Bool×Site,ringProduct K (tourEquiv (s,t)))=
      4*(ringProduct K (shape s)+ringProduct (fun i j=>K j i) (shape s)):=by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    have f(j:Site):ringProduct K (tourEquiv (s,false,j))=ringProduct K (shape s):=shift_product K _ j
    have g(j:Site):ringProduct K (tourEquiv (s,true,j))=ringProduct (fun i l=>K l i) (shape s):=reverse_product K _ j
    simp only [f,g,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  simp only [h,Finset.mul_sum]

theorem orientation_removed_after_color_sum {R C:Type*}[CommSemiring R][Fintype C]
    (K:C→Site→Site→R)(rev:C≃C)(cov:∀p i j,K p j i=K (rev p) i j)(w:Site→Site):
    (∑p:C,ringProduct (fun i j=>K p j i) w)=∑p:C,ringProduct (K p) w:=by
  calc
    _=∑p:C,ringProduct (K (rev p)) w:=by
      apply sum_congr rfl;intro p _
      have E:(fun i j=>K p j i)=K (rev p):=funext (fun i=>funext (fun j=>cov p i j))
      rw [E]
    _=_:=Equiv.sum_comp rev (fun p=>ringProduct (K p) w)

theorem all_connected_three_boxes {R C:Type*}[CommSemiring R][Fintype C]
    (K:C→Site→Site→R)(rev:C≃C)(cov:∀p i j,K p j i=K (rev p) i j):
    2*(∑σ:Equiv.Perm Site,∑p:C,ringProduct (K p) σ)=16*(∑s:Fin 3,∑p:C,ringProduct (K p) (shape s)):=by
  rw [Finset.sum_comm];simp only [all_permutation_cycles,←Finset.mul_sum]
  rw [Finset.sum_comm]
  have h(s:Fin 3):(∑p:C,(ringProduct (K p) (shape s)+ringProduct (fun i j=>K p j i) (shape s)))=
      2*(∑p:C,ringProduct (K p) (shape s)):=by
    rw [Finset.sum_add_distrib,orientation_removed_after_color_sum K rev cov];ring
  simp only [h,←Finset.mul_sum];ring

#print axioms tours_biject
#print axioms all_connected_three_boxes
end AdS4CFT3.M2FourMarks
