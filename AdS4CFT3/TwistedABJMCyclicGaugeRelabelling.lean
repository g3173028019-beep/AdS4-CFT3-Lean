import AdS4CFT3.TwistedABJMCyclicOnShellHandle
/-! # Independent relabeling of both genuinely physical gauge nodes
The finite-rank cyclic reduction produces labels (i,s), whereas
the original index enumerates each node separately. One cannot cancel
a factorial or identify two Weyl sums by pretending the two gauges use
one common labeling. The ordinary on-shell Jacobian transforms by
conjugation with the block permutation e₁⊕e₂, the ordered vector and
matter products are separately invariant, and the Cartan monomial
splits into its two independent node products. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Matrix Complex
variable {J K:Type*}[Fintype J][Fintype K]

theorem independently_relabel_logJac (k:ℕ)(Y:Flavors)(u v:K→ℂ)(e f:J≃K):
    originalLogJacobian k Y (u∘e) (v∘f)=
      (originalLogJacobian k Y u v).submatrix (e.sumCongr f) (e.sumCongr f):=by
  ext i j
  rcases i with a|a <;>rcases j with b|b
  · change (if a=b then (k:ℂ)-∑h:J,tangentEdge Y (v (f h)/u (e a)) else 0)=
      (if e a=e b then (k:ℂ)-∑h:K,tangentEdge Y (v h/u (e a)) else 0)
    rw [Equiv.sum_comp f (fun h=>tangentEdge Y (v h/u (e a))),e.apply_eq_iff_eq]
  · rfl
  · rfl
  · change (if a=b then (k:ℂ)+∑h:J,tangentEdge Y (v (f a)/u (e h)) else 0)=
      (if f a=f b then (k:ℂ)+∑h:K,tangentEdge Y (v (f a)/u h) else 0)
    rw [Equiv.sum_comp e (fun h=>tangentEdge Y (v (f a)/u h)),f.apply_eq_iff_eq]

theorem independent_Bethe_relabel {k:ℕ}{τ:ℂ}{Y:Flavors}{u v:K→ℂ}
    (S:solutions k τ Y u v)(e f:J≃K):solutions k τ Y (u∘e) (v∘f):=by
  constructor
  · intro i;change u (e i)^k*(∏j:J,matter Y (v (f j)/u (e i)))=1
    rw [Equiv.prod_comp f (fun z=>matter Y (v z/u (e i)))];exact S.1 (e i)
  · intro j;change τ*(v (f j)^k*(∏i:J,matter Y (v (f j)/u (e i))))=1
    rw [Equiv.prod_comp e (fun z=>matter Y (v (f j)/u z))];exact S.2 (f j)

theorem independent_cartan_factorization (u v:K→ℂ):
    cartanWeight u v=((∏i:K,u i)*(∏j:K,v j))^(Fintype.card K):=by
  simp only [cartanWeight,Finset.prod_pow,prod_mul_distrib,mul_pow]

theorem chiral_independent_order (Y:Flavors)(u v:K→ℂ)(e f:J≃K):
    chiralNumerator Y (u∘e) (v∘f)=chiralNumerator Y u v:=by
  have inner(i:J):(∏j:J,fourChirals Y (u (e i)) (v (f j)))=∏j:K,fourChirals Y (u (e i)) (v j):=
    Equiv.prod_comp f (fun j=>fourChirals Y (u (e i)) (v j))
  change (∏i:J,∏j:J,fourChirals Y (u (e i)) (v (f j)))=_
  simp only [inner];exact Equiv.prod_comp e (fun i=>∏j:K,fourChirals Y (u i) (v j))

theorem individual_Weyl_independent [DecidableEq J][DecidableEq K](e:J≃K)(u:K→ℂ):
    vectorWeyl (u∘e)=vectorWeyl u:=by
  have entry(i j:J):vectorEntry (u∘e) i j=vectorEntry u (e i) (e j):=by
    simp only [vectorEntry,e.apply_eq_iff_eq,Function.comp_apply]
  have inner(i:J):(∏j:J,vectorEntry u (e i) (e j))=∏j:K,vectorEntry u (e i) j:=
    Equiv.prod_comp e (fun j=>vectorEntry u (e i) j)
  simp only [vectorWeyl,entry,inner];exact Equiv.prod_comp e (fun i=>∏j:K,vectorEntry u i j)

theorem both_gauge_orderings_same_handle {k:ℕ}{τ:ℂ}{Y:Flavors}{u v:K→ℂ}
    (S:solutions k τ Y u v)(e f:J≃K):
    handleElement k τ Y (u∘e) (v∘f)=handleElement k τ Y u v:=by
  have ct:cartanWeight (u∘e) (v∘f)=cartanWeight u v:=by
    simp only [independent_cartan_factorization,Function.comp_apply,Fintype.card_congr e,Equiv.prod_comp e u,
      Equiv.prod_comp f v]
  rw [handleElement,handleElement,original_on_solutions (independent_Bethe_relabel S e f),original_on_solutions S,
    independently_relabel_logJac,Matrix.det_submatrix_equiv_self,chiral_independent_order]
  simp only [fullDenominator,ct,individual_Weyl_independent,Fintype.card_congr e]

#print axioms independently_relabel_logJac
#print axioms both_gauge_orderings_same_handle
end AdS4CFT3.Twisted.CyclicSector

