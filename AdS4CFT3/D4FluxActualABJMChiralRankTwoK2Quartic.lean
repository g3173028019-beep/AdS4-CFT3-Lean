import AdS4CFT3.D4FluxActualABJMChiralRankTwoExplicitCount

/-! # Actual U(2) k=2 signed chiral quartic sector

In the A,B chiral grading, degree four permits total
topological charges −2,−1,0,1,2. The actual signed
GNO/Weyl coefficient-sector dimensions are
  11,20,28,20,11.
These are derived from the genuine ordered row count
and the coincident-row correction, not imposed as
Hilbert-series coefficients. They are the diagonal
classical branch count, not a statement about
arbitrary repeated nonabelian blocks or interacting OPEs. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralRankTwoK2Quartic
open D4FluxActualABJMChiralSignedOrbitSector (signedSector)
open D4FluxActualABJMChiralSignedCoefficientBasis (actual_signed_rank)
open D4FluxActualABJMChiralRankTwoPairLabels (OrderedAB DiagAB exact_two_color_AB_count)
open D4FluxActualABJMChiralRankTwoExplicitCount
  (exact_ordered_AB_count exact_diag_AB_count splitAllowed splitCount diagAllowed)
def arithmeticOrdered (a b:ℕ):ℕ:=
  ∑p:Fin (a+1)×Fin (b+1),
    if (2:ℤ)∣(p.1.val:ℤ)-p.2.val ∧ (2:ℤ)∣((a-p.1.val:ℕ):ℤ)-(b-p.2.val:ℕ)
    then ((p.1.val+1)*(p.2.val+1))*((a-p.1.val+1)*(b-p.2.val+1)) else 0
def arithmeticDiag (a b:ℕ):ℕ:=
  if 2*(a/2)=a∧2*(b/2)=b∧(2:ℤ)∣((a/2:ℕ):ℤ)-(b/2:ℕ)
  then (a/2+1)*(b/2+1) else 0
theorem arithmetic_ordered_eq (a b:ℕ):Nat.card (OrderedAB 2 a b)=arithmeticOrdered a b:=by
  rw [exact_ordered_AB_count]
  unfold arithmeticOrdered
  apply Finset.sum_congr rfl
  intro p _
  unfold splitAllowed splitCount
  split_ifs <;> first | rfl | omega
theorem arithmetic_diag_eq (a b:ℕ):Nat.card (DiagAB 2 a b)=arithmeticDiag a b:=by
  rw [exact_diag_AB_count]
  unfold arithmeticDiag diagAllowed
  split_ifs <;> first | rfl | omega
theorem five_arithmetic_counts (a:Fin 5):
    arithmeticOrdered a.val (4-a.val)+arithmeticDiag a.val (4-a.val)=
      2*(![11,20,28,20,11]:Fin 5→ℕ) a:=by
  fin_cases a <;> decide
theorem exact_quartic_rank (a:Fin 5):
    Module.finrank ℂ (signedSector 2 2 4 ((a.val:ℤ)-(4-a.val:ℕ)))=
      (![11,20,28,20,11]:Fin 5→ℕ) a:=by
  have H:=exact_two_color_AB_count 2 a.val (4-a.val)
  rw [arithmetic_ordered_eq,arithmetic_diag_eq,five_arithmetic_counts] at H
  have E:a.val+(4-a.val)=4:=Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt)
  rw [E] at H
  rw [actual_signed_rank,←Nat.card_eq_fintype_card]
  omega
theorem neutral_quartic:Module.finrank ℂ (signedSector 2 2 4 0)=28:=by
  simpa using exact_quartic_rank (2:Fin 5)
theorem positive_unit_quartic:Module.finrank ℂ (signedSector 2 2 4 2)=20:=by
  simpa using exact_quartic_rank (3:Fin 5)
theorem positive_double_quartic:Module.finrank ℂ (signedSector 2 2 4 4)=11:=by
  simpa using exact_quartic_rank (4:Fin 5)
end AdS4CFT3.D4FluxActualABJMChiralRankTwoK2Quartic
#print axioms AdS4CFT3.D4FluxActualABJMChiralRankTwoK2Quartic.exact_quartic_rank
