import AdS4CFT3.D4FluxActualMultiflavorResidualRing

/-! # Actual elementary level-k mixed-flavor monopole dressings

The row lattice selected by the independent residual phase consists
of precisely k-divisible total degrees. Every such nonnegative
four-flavor exponent decomposes constructively into a finite sequence
of degree-k exponent rows, irrespective of zeros or mixed flavors.
The corresponding actual Cartesian single-brane monomial is the
product of the elementary mixed dressings. No choice of a kth root
of a Cartan coordinate, or separate divisibility of flavor charges,
is made. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualVeroneseBraneLetters
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualMultiflavorResidualRing (Row weight rowExponent rowExponent_entry rowMonomial rowMonomial_cartan)
def atom (a:Fin 4):Row:=fun b=>if b=a then 1 else 0
@[simp] theorem atom_weight (a:Fin 4):weight (atom a)=1:=by
  classical
  simp [weight,atom,Finset.sum_ite_eq']
theorem weight_add (r s:Row):weight (r+s)=weight r+weight s:=by simp [weight,Finset.sum_add_distrib]
theorem weight_zero_iff (r:Row):weight r=0 ↔ r=0:=by
  constructor
  · intro H;funext a
    have E:r a≤weight r:=Finset.single_le_sum (fun b _=>Nat.zero_le (r b)) (Finset.mem_univ _)
    rw [H] at E
    exact Nat.eq_zero_of_le_zero E
  · rintro rfl;simp [weight]
theorem weight_sub {r s:Row} (H:s≤r):weight (r-s)+weight s=weight r:=by
  rw [←weight_add]
  congr;funext a
  exact Nat.sub_add_cancel (H a)
theorem exists_subrow (r:Row) (d:ℕ) (h:d≤weight r):
    ∃s:Row,s≤r ∧ weight s=d:=by
  classical
  induction d with
  | zero=>exact ⟨0,fun a=>Nat.zero_le _,by simp [weight]⟩
  | succ d IH=>
    obtain ⟨s,hs,H⟩:=IH (by omega)
    have E:∃a:Fin 4,s a<r a:=by
      by_contra! Z
      have Q:s=r:=le_antisymm hs Z
      rw [Q] at H;omega
    obtain ⟨a,A⟩:=E
    refine ⟨s+atom a,?_,by rw [weight_add,H,atom_weight]⟩
    intro b
    by_cases B:b=a
    · subst b;simp [atom];omega
    · simpa [atom,B] using hs b
theorem decompose (k m:ℕ) (r:Row) (h:weight r=k*m):
    ∃v:Fin m→Row,(∀j,weight (v j)=k)∧∀a:Fin 4,(∑j,v j a)=r a:=by
  classical
  induction m generalizing r with
  | zero=>
    rw [Nat.mul_zero,weight_zero_iff] at h
    subst r
    exact ⟨Fin.elim0,fun j=>Fin.elim0 j,by simp⟩
  | succ m IH=>
    have K:k≤weight r:=by rw [h,Nat.mul_succ];omega
    obtain ⟨s,hs,H⟩:=exists_subrow r k K
    have E:=weight_sub hs
    have Q:weight (r-s)=k*m:=by rw [H,h,Nat.mul_succ] at E;omega
    obtain ⟨v,hv,S⟩:=IH (r-s) Q
    refine ⟨Fin.cons s v,?_,?_⟩
    · intro j;cases j using Fin.cases <;> simp [H,hv]
    · intro a
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      rw [S]
      exact Nat.add_sub_of_le (hs a)
theorem rowExponent_add {N:ℕ} (i:Fin N) (r s:Row):
    rowExponent i (r+s)=rowExponent i r+rowExponent i s:=by
  ext ia;rcases ia with ⟨j,a⟩
  by_cases h:i=j <;>simp [rowExponent_entry,h,Finsupp.add_apply]
theorem rowMonomial_zero {N:ℕ} (i:Fin N):rowMonomial i 0=1:=by
  have E:rowExponent i 0=0:=by
    ext ia;rcases ia with ⟨j,a⟩
    simp [rowExponent_entry]
  simp [rowMonomial,E]
theorem rowMonomial_add {N:ℕ} (i:Fin N) (r s:Row):
    rowMonomial i (r+s)=rowMonomial i r*rowMonomial i s:=by
  rw [rowMonomial,rowMonomial,rowMonomial,rowExponent_add,monomial_mul_monomial,mul_one]
def degreeKRows (k:ℕ):Type:={r:Row // weight r=k}
instance (k:ℕ):Fintype (degreeKRows k):=Fintype.ofInjective
  (fun r a=> (⟨r.val a,by
    have E:r.val a≤weight r.val:=Finset.single_le_sum (fun b _=>Nat.zero_le (r.val b)) (Finset.mem_univ _)
    rw [r.property] at E;exact Nat.lt_succ_of_le E⟩:Fin (k+1)))
  (by intro r s E;apply Subtype.ext;funext a;exact congrArg Fin.val (congrFun E a))
theorem actual_decomposition {N k m:ℕ} (i:Fin N) (r:Row) (H:weight r=k*m):
    ∃v:Fin m→degreeKRows k,rowMonomial i r=∏j:Fin m,rowMonomial i (v j).val:=by
  obtain ⟨v,hv,E⟩:=decompose k m r H
  refine ⟨fun j=>⟨v j,hv j⟩,?_⟩
  have F:(∑j:Fin m,v j)=r:=by funext a;simpa only [Finset.sum_apply] using E a
  -- The finite product follows from the actual monomial semigroup law.
  rw [←F]
  induction (Finset.univ:Finset (Fin m)) using Finset.induction_on with
  | empty=>simp [rowMonomial_zero]
  | insert j S hj IH=>rw [Finset.sum_insert hj,Finset.prod_insert hj,rowMonomial_add,IH]
end AdS4CFT3.D4FluxActualVeroneseBraneLetters
#print axioms AdS4CFT3.D4FluxActualVeroneseBraneLetters.decompose
#print axioms AdS4CFT3.D4FluxActualVeroneseBraneLetters.actual_decomposition
