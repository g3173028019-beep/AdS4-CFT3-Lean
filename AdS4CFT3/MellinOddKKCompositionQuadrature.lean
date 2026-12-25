import AdS4CFT3.MellinOddKKChargeCircuit
/-!
# Exact finite-composition quadrature of the four-index CGP polynomial

The archival Mack definition sums over functions Fin 4 → Fin (J+1)
with a single total-index constraint. A symbolic angular program should
not assume that replacing that sum by three loops with a remainder,
and clipping two loops to the Newton node, leaves it unchanged.
This module proves the reindexing, including all boundary and zero cases.
There is no expansion in spin or in external charge.
-/
namespace AdS4CFT3.MellinOddKKCompositionQuadrature
open Finset MellinOddKKChargeCircuit
open MellinChargeGermCertificate (Entry)

/-- The four ordered external legs, with no symmetrization or multiplicity. -/
def four {T : Type*} : (Fin 4→T) ≃ T×T×T×T where
  toFun K := (K 0,K 1,K 2,K 3)
  invFun t := ![t.1,t.2.1,t.2.2.1,t.2.2.2]
  left_inv K := by funext i; fin_cases i <;> rfl
  right_inv t := by obtain ⟨a,b,c,d⟩:=t;rfl

/-- Remove a tail of a finite range, using a proved exact zero and
not a numerical tolerance. The upper bound is inclusive. -/
theorem prune {T:Type*} [AddCommMonoid T] (f:ℕ→T) {L H:ℕ} (h:L≤H)
    (V:∀j,L<j→j≤H→f j=0) :
    ∑j∈range (H+1),f j = ∑j∈range (L+1),f j := by
  symm
  apply sum_subset (Finset.range_mono (by omega))
  intro j hj hcut
  simp only [mem_range] at hj hcut
  exact V j (by omega) (by omega)

/-- Integrate out the fourth index. The natural-number subtractions
are only used when there is an admissible nonnegative fourth index. -/
theorem last {T:Type*} [AddCommMonoid T] (f:ℕ→T) (a b c:ℕ)
    {M J:ℕ} (h:M≤J) :
    ∑d∈range (J+1),(if a+b+c+d=M then f d else 0) =
      if a+b+c≤M then f (M-a-b-c) else 0 := by
  by_cases H:a+b+c≤M
  · rw [ite_eq_left H]
    have k:(M-a-b-c)∈range (J+1):=mem_range.mpr (by omega)
    rw [sum_eq_single_of_mem (M-a-b-c) k]
    · rw [ite_eq_left (by omega)]
    · intro d hd ne
      exact ite_eq_right (by omega)
  · rw [ite_eq_right H]
    apply sum_eq_zero;intro d hd;exact ite_eq_right (by omega)

/-- The unrestricted four-function sum in iterated Cartesian coordinates. -/
theorem expand_four {T:Type*} [AddCommMonoid T] (F:ℕ→ℕ→ℕ→ℕ→T) (J M:ℕ) :
    (∑K : Fin 4→Fin (J+1) with
      (K 0).val+(K 1).val+(K 2).val+(K 3).val=M,
        F (K 0) (K 1) (K 2) (K 3)) =
      ∑a∈range (J+1),∑b∈range (J+1),∑c∈range (J+1),∑d∈range (J+1),
        if a+b+c+d=M then F a b c d else 0 := by
  classical
  let g (a b c d:ℕ) := if a+b+c+d=M then F a b c d else 0
  rw [Finset.sum_filter]
  change (∑K : Fin 4→Fin (J+1),g (K 0) (K 1) (K 2) (K 3))=_
  rw [Fintype.sum_equiv (four (T:=Fin (J+1))) (fun K=>g (K 0) (K 1) (K 2) (K 3)) (fun t=>g t.1 t.2.1 t.2.2.1 t.2.2.2) (fun _=>rfl)]
  simp only [Fintype.sum_prod_type]
  iterate 3
    rw [←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j hj
  rw [←Fin.sum_univ_eq_sum_range]

/-- Positive-integer mesh nodes force (-m)_b (-m)_c to vanish off
the two stated ranges. This theorem is independent of a particular
Pochhammer normalization and works for sign-indefinite summands. -/
theorem reindex {T:Type*} [AddCommMonoid T] (F:ℕ→ℕ→ℕ→ℕ→T) (m:ℕ)
    {M J:ℕ} (h:M≤J)
    (Z:∀a b c d,m<b ∨ m<c → F a b c d=0) :
    (∑K : Fin 4→Fin (J+1) with
      (K 0).val+(K 1).val+(K 2).val+(K 3).val=M,
        F (K 0) (K 1) (K 2) (K 3)) =
      ∑a∈range (M+1),∑b∈range (min m (M-a)+1),
        ∑c∈range (min m (M-a-b)+1),F a b c (M-a-b-c) := by
  rw [expand_four]
  simp_rw [last _ _ _ _ h]
  rw [prune _ h]
  · apply sum_congr rfl
    intro a ha
    simp only [mem_range] at ha
    rw [prune _ (show min m (M-a)≤J by omega)]
    · apply sum_congr rfl
      intro b hb
      simp only [mem_range] at hb
      rw [prune _ (show min m (M-a-b)≤J by omega)]
      · apply sum_congr rfl;intro c hc
        simp only [mem_range] at hc
        exact ite_eq_left (by omega)
      · intro c hc hJ
        split_ifs with H
        · exact Z _ _ _ _ (Or.inr (by omega))
        · rfl
    · intro b hb hJ
      apply sum_eq_zero
      intro c hc
      split_ifs with H
      · exact Z _ _ _ _ (Or.inl (by omega))
      · rfl
  · intro a ha hJ
    apply sum_eq_zero;intro b hb
    apply sum_eq_zero;intro c hc
    exact ite_eq_right (by omega)

/-- Pointwise Pochhammer used only for evaluating the symbolic Entry
at a particular rational external charge. -/
def poch (a:ℚ) : ℕ→ℚ
  | 0=>1
  | n+1=>(a+n)*poch a n

@[simp] theorem rising_phys (s:Entry) (k:ℕ) (p:ℚ) :
    (rising s k).phys p = poch (s.phys p) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rising,Entry.mul_val,Entry.add_val,ih]
    rfl

/-- Exact truncation at a negative integer in either angular coordinate
and in the radial summation. -/
theorem poch_neg_nat {n k:ℕ} (h:n<k) : poch (-(n:ℚ)) k=0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [poch]
    rcases Nat.eq_or_lt_of_le (show n≤k by omega) with rfl|hk
    · simp
    · simp [ih hk]

theorem angular_zero (u:Entry) (J d m r a b c e:ℕ) (p:ℚ)
    (z:m<b ∨ m<c) : (angular u J d m r a b c e).phys p=0 := by
  unfold angular
  simp only [Entry.div_val,Entry.mul_val,rising_phys,Entry.lit_val]
  rcases z with hb|hc <;> simp [poch_neg_nat (by assumption : m < _)]

/-- The exact original admissible quadruples for every mesh node.
No implicit m- or J-dependent tail remains. -/
theorem angular_compositions (u:Entry) (J d m r:ℕ) (p:ℚ) :
    (angularSum u J d m r).phys p =
    ∑K : Fin 4→Fin (J+1) with
      (K 0).val+(K 1).val+(K 2).val+(K 3).val=J-2*r,
      (angular u J d m r (K 0) (K 1) (K 2) (K 3)).phys p := by
  unfold angularSum
  simp only [Entry.sum_val]
  exact (reindex _ m (Nat.sub_le J (2*r)) (fun a b c e=>angular_zero u J d m r a b c e p)).symm

theorem radial_zero (u:Entry) (J d r:ℕ) (p:ℚ) (z:d<r) :
    (radial u J d r).phys p=0 := by
  unfold radial
  simp only [Entry.div_val,Entry.mul_val,rising_phys,Entry.neg_val,N,Entry.lit_val]
  simp [poch_neg_nat z]

/-- Joint radial and angular untruncation: the exact domain in the
original general-spin four-index CGP polynomial. -/
theorem original_domain (u:Entry) (J d m:ℕ) (p:ℚ) :
    (node u J d m).phys p =
    ∑r∈range (J/2+1),(radial u J d r).phys p *
      ∑K : Fin 4→Fin (J+1) with
        (K 0).val+(K 1).val+(K 2).val+(K 3).val=J-2*r,
        (angular u J d m r (K 0) (K 1) (K 2) (K 3)).phys p := by
  unfold node
  simp only [Entry.sum_val,Entry.mul_val,angular_compositions]
  symm
  exact prune _ (min_le_right ..) (fun r h hd=>by rw [radial_zero _ _ _ _ _ (by omega),zero_mul])

#print axioms original_domain
end AdS4CFT3.MellinOddKKCompositionQuadrature
