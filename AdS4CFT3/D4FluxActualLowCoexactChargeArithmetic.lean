import AdS4CFT3.D4FluxActualFirstChargeArithmetic
import AdS4CFT3.D4FluxActualJointChargeRecurrence

/-! # True lowest coexact one- and two-form Hopf charges

The radial harmonic sources of degree zero are the actual
constant two-forms and three-forms. The null tensor labels
reduce to the proven finite constant exterior labels, so
each count is an exact kernel rank. The first one-form
layer has charges −2,0,+2 with ranks 6,16,6. The first
two-form layer has charges −3,−1,+1,+3 with ranks 4,24,24,4.
These are physical angular multiplicities by the actual
radial Haar injection, rather than characters fed into
a KK field table. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualLowCoexactChargeArithmetic
open D4FluxActualJointChargeRecurrence (jointRank initial)
open D4FluxActualDegreeOneChargeLabels (constantEquiv ConstantLabel)
open D4FluxActualFirstChargeArithmetic (constantFinset constantConcrete_card)
open D4FluxActualNullFormBasisCharge (exteriorWeight)
open D4FluxActualSignedChargeDecomposition (exterior_bound)
open D4FluxActualCurlExtremalFirstCharge (exterior_parity)
set_option maxRecDepth 4000

theorem constant_rank (p:ℕ) (q:ℤ):jointRank 0 p q=(constantFinset p q).card:=by
  rw [initial,←Fintype.card_congr (constantEquiv p q),constantConcrete_card]
theorem grade_two_neg:jointRank 0 2 (-2)=6:=by rw [constant_rank];decide
theorem grade_two_zero:jointRank 0 2 0=16:=by rw [constant_rank];decide
theorem grade_two_pos:jointRank 0 2 2=6:=by rw [constant_rank];decide
theorem grade_three_neg_top:jointRank 0 3 (-3)=4:=by rw [constant_rank];decide
theorem grade_three_neg:jointRank 0 3 (-1)=24:=by rw [constant_rank];decide
theorem grade_three_pos:jointRank 0 3 1=24:=by rw [constant_rank];decide
theorem grade_three_pos_top:jointRank 0 3 3=4:=by rw [constant_rank];decide
theorem rank_of_wrong_parity {p:ℕ} {q:ℤ} (h:¬(2:ℤ)∣q-(p:ℤ)):jointRank 0 p q=0:=by
  rw [constant_rank]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  have E:=(D4FluxActualFirstChargeArithmetic.constantFinset_mem p q s).mp hs
  exact h (by simpa [E.1,E.2] using exterior_parity s)
theorem rank_outside_window {p:ℕ} {q:ℤ} (h:¬ |q|≤(p:ℤ)):jointRank 0 p q=0:=by
  rw [constant_rank]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  have E:=(D4FluxActualFirstChargeArithmetic.constantFinset_mem p q s).mp hs
  exact h (by simpa [E.1,E.2] using exterior_bound s)
theorem lowest_oneform_charge (q:ℤ):jointRank 0 2 q=
    if q=0 then 16 else if q=2∨q= -2 then 6 else 0:=by
  by_cases H:|q|≤(2:ℤ)
  · obtain ⟨hl,hu⟩:=abs_le.mp H
    have A:jointRank 0 2 (-1)=0:=rank_of_wrong_parity (by decide)
    have B:jointRank 0 2 1=0:=rank_of_wrong_parity (by decide)
    interval_cases q <;>norm_num [grade_two_neg,grade_two_zero,grade_two_pos,A,B]
  · rw [rank_outside_window H]
    have E:q≠0:=by intro e;subst q;norm_num at H
    have F:¬(q=2∨q= -2):=by rintro (rfl|rfl) <;>norm_num at H
    simp [E,F]
theorem lowest_twoform_charge (q:ℤ):jointRank 0 3 q=
    if q=1∨q= -1 then 24 else if q=3∨q= -3 then 4 else 0:=by
  by_cases H:|q|≤(3:ℤ)
  · obtain ⟨hl,hu⟩:=abs_le.mp H
    have A:jointRank 0 3 (-2)=0:=rank_of_wrong_parity (by decide)
    have B:jointRank 0 3 0=0:=rank_of_wrong_parity (by decide)
    have C:jointRank 0 3 2=0:=rank_of_wrong_parity (by decide)
    interval_cases q <;>norm_num [grade_three_neg_top,grade_three_neg,grade_three_pos,grade_three_pos_top,A,B,C]
  · rw [rank_outside_window H]
    have E:¬(q=1∨q= -1):=by rintro (rfl|rfl) <;>norm_num at H
    have F:¬(q=3∨q= -3):=by rintro (rfl|rfl) <;>norm_num at H
    simp [E,F]
end D4FluxActualLowCoexactChargeArithmetic
#print axioms AdS4CFT3.D4FluxActualLowCoexactChargeArithmetic.lowest_oneform_charge
#print axioms AdS4CFT3.D4FluxActualLowCoexactChargeArithmetic.lowest_twoform_charge
