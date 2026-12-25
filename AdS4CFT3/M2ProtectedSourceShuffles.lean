import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Tactic
/-! # Literal noncommutative source expansion for protected polarizations
A coefficient of (C x + X C d)^n is the sum over *distinct* placement
strings, even when x and d do not commute. Normalizing by binomial n k
therefore gives exactly equal-weight symmetrization and not block normal
order or an average over cyclic slot order alone. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2ProtectedSourceShuffles
open Finset Polynomial
def headEmb (h:Bool):List Bool ↪ List Bool:=⟨fun l=>h::l,fun _ _ e=>(List.cons.inj e).2⟩
def strings:ℕ→ℕ→Finset (List Bool)
  | 0,0=>{[]}
  | 0,_+1=>∅
  | n+1,0=>(strings n 0).map (headEmb false)
  | n+1,k+1=>(strings n (k+1)).map (headEmb false)∪(strings n k).map (headEmb true)

theorem prefix_ne (s t:Finset (List Bool)):
    Disjoint (s.map (headEmb false)) (t.map (headEmb true)):=by
  apply Finset.disjoint_left.mpr
  rintro l a b;obtain ⟨u,_,rfl⟩:=Finset.mem_map.mp a;obtain ⟨v,_,bad⟩:=Finset.mem_map.mp b
  cases bad

theorem prefix_mem (a b:Bool)(s:Finset (List Bool))(l:List Bool):
    b::l∈s.map (headEmb a) ↔ a=b ∧ l∈s:=by
  constructor
  · intro h;obtain ⟨u,inside,e⟩:=Finset.mem_map.mp h
    change a::u=b::l at e;cases e;exact ⟨rfl,inside⟩
  · rintro ⟨rfl,mem⟩;exact Finset.mem_map.mpr ⟨l,mem,rfl⟩

theorem empty_excluded (a:Bool)(s:Finset (List Bool)):([]:List Bool)∉s.map (headEmb a):=by
  intro h;obtain ⟨u,_,eq⟩:=Finset.mem_map.mp h;cases eq

theorem correct_strings (n k:ℕ)(l:List Bool):
    l∈strings n k ↔ l.length=n∧l.count true=k:=by
  induction n generalizing k l with
  | zero=>cases k <;>cases l <;>simp [strings]
  | succ n ih=>
    cases l with
    | nil=>cases k <;>simp [strings,headEmb]
    | cons x xs=>cases x <;>cases k <;>simp only [strings,Finset.mem_union,prefix_mem,ih] <;>simp

theorem count_strings (n k:ℕ):(strings n k).card=n.choose k:=by
  induction n generalizing k with
  | zero=>cases k <;>simp [strings]
  | succ n ih=>
    cases k with
    | zero=>simp [strings,ih]
    | succ k=>rw [strings,Finset.card_union_of_disjoint (prefix_ne _ _),Finset.card_map,
        Finset.card_map,ih,ih,Nat.choose_succ_succ,add_comm]

variable {A:Type*}[Ring A]
def word (x d:A):List Bool→A
  | []=>1
  | false::l=>x*word x d l
  | true::l=>d*word x d l
def pencil (x d:A):Polynomial A:=C x+X*C d

theorem zero_contact (x d:A)(f:Polynomial A):(pencil x d*f).coeff 0=x*f.coeff 0:=by
  rw [pencil,add_mul,mul_assoc,Polynomial.coeff_add,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul_zero,add_zero]
theorem contact (x d:A)(f:Polynomial A)(k:ℕ):
    (pencil x d*f).coeff (k+1)=x*f.coeff (k+1)+d*f.coeff k:=by
  rw [pencil,add_mul,mul_assoc,Polynomial.coeff_add,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul,Polynomial.coeff_C_mul]

theorem source_coefficient (x d:A)(n k:ℕ):
    ((pencil x d)^n).coeff k=∑l∈strings n k,word x d l:=by
  induction n generalizing k with
  | zero=>cases k <;>simp [strings,word,Polynomial.coeff_one]
  | succ n ih=>
    rw [pow_succ']
    cases k with
    | zero=>rw [strings,zero_contact,Finset.sum_map,ih,Finset.mul_sum];rfl
    | succ k=>
      rw [strings,contact,Finset.sum_union (prefix_ne _ _),Finset.sum_map,Finset.sum_map,ih,ih,
        Finset.mul_sum,Finset.mul_sum];rfl

#print axioms count_strings
#print axioms source_coefficient
end AdS4CFT3.M2ProtectedSourceShuffles
