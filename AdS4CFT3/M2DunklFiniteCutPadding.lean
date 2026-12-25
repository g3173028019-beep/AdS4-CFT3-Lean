import AdS4CFT3.M2DunklFiniteTwoMomentumOrdering
/-! # Finite support for the physical trace-channel census
Equivalent rectangular and simplex sums are needed to exchange the
cut count and trace count. All equalities are finite; no interchange
of limits, independence of traces, or missing boundary modes. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset
variable {R:Type*}[AddCommMonoid R]

theorem crop_initial (a b:ℕ)(h:a≤b)(f:ℕ→R):
    (∑r∈range b,if r<a then f r else 0)=∑r∈range a,f r:=by
  rw [show b=a+(b-a) by omega,Finset.sum_range_add]
  have z:(∑r∈range (b-a),if a+r<a then f (a+r) else 0)=0:=by
    apply Finset.sum_eq_zero;intro r _;rw [if_neg (by omega)]
  rw [z,add_zero]
  exact Finset.sum_congr rfl fun i hi=>if_pos (mem_range.mp hi)

theorem restricted_gap_square (m:ℕ)(f:ℕ→ℕ→R):
    (∑p:Places m,f (front p) (back p))=
      ∑s∈range (m+1),∑t∈range (m+1),if s+t≤m then f s t else 0:=by
  let pred:Fin (m+1)×Fin (m+1)→Prop:=fun z=>(z.1:ℕ)+(z.2:ℕ)≤m
  let F:Fin (m+1)×Fin (m+1)→R:=fun z=>f z.1 z.2
  have h:=Finset.sum_subtype (p:=pred) (F:=inferInstanceAs (Fintype (Places m))) (univ.filter pred) (fun x=>by simp) F
  change (∑p:Subtype pred,F p.val)=_
  rw [←h,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [F,pred]
  have inner(s:Fin (m+1)):(∑t:Fin (m+1),if s.val+t.val≤m then f s.val t.val else 0)=
    ∑t∈range (m+1),if s.val+t≤m then f s.val t else 0:=
    Fin.sum_univ_eq_sum_range (fun t=>if s.val+t≤m then f s.val t else 0) (m+1)
  simp only [inner]
  exact Fin.sum_univ_eq_sum_range (fun s=>∑t∈range (m+1),if s+t≤m then f s t else 0) (m+1)

/-- Extend by zero past a fixed maximal total degree. -/
theorem extend_simplex (m n:ℕ)(mn:m+1≤n)(f:ℕ→ℕ→R):
    (∑p:Places m,f (front p) (back p))=
      ∑s∈range n,∑t∈range n,if s+t≤m then f s t else 0:=by
  rw [restricted_gap_square]
  have row(s:ℕ):(∑t∈range n,if s+t≤m then f s t else 0)=
      if s<m+1 then (∑t∈range (m+1),if s+t≤m then f s t else 0) else 0:=by
    by_cases h:s<m+1
    · rw [if_pos h,←crop_initial (m+1) n mn (fun t=>if s+t≤m then f s t else 0)]
      apply Finset.sum_congr rfl;intro t _
      by_cases ht:t<m+1
      · rw [if_pos ht]
      · rw [if_neg ht,if_neg (show ¬s+t≤m by omega)]
    · rw [if_neg h];apply Finset.sum_eq_zero;intro t _;rw [if_neg (by omega)]
  simp only [row,crop_initial _ _ mn]

/-- When q≤m+2, the cut conditions enforce the shell s+t+u=m;
the leftover exponent u=m-t-s is never negative on an active pair. -/
theorem crop_two_cuts (m q k:ℕ)(qm:q≤m+2)(kq:k≤q)(f:ℕ→ℕ→R):
    (∑p:Places m,if front p+back p+2≤q then
        (if front p<k then f (front p) (back p) else 0) else 0)=
      ∑t∈range k,∑s∈range (q-1-t),f t s:=by
  rw [extend_simplex m (m+3) (by omega) (fun t s=>if t+s+2≤q then (if t<k then f t s else 0) else 0)]
  have row(t s:ℕ):
      (if t+s≤m then (if t+s+2≤q then (if t<k then f t s else 0) else 0) else 0)=
        if t<k then (if s<q-1-t then f t s else 0) else 0:=by
    split_ifs <;>first | rfl | (exfalso;omega)
  simp only [row]
  have inner(t:ℕ):(∑s∈range (m+3),if t<k then (if s<q-1-t then f t s else 0) else 0)=
      if t<k then ∑s∈range (q-1-t),f t s else 0:=by
    by_cases kt:t<k
    · simp only [if_pos kt,crop_initial _ _ (show q-1-t≤m+3 by omega)]
    · simp [kt]
  simp only [inner,crop_initial _ _ (show k≤m+3 by omega)]

#print axioms crop_two_cuts
end AdS4CFT3.M2DunklFinite
