import AdS4CFT3.D4FluxActualSchurCrossingParity

/-! # The actual added Young ribbon of a positive dressed power sum

For a valid positive one-fermion jump, the row lengths after unfill
are unchanged outside the crossed interval, while each intermediate
row becomes the next old row plus one box. The last crossed row
receives the remainder of the jump. Adjacent added rows meet in
exactly one column; nonempty row intervals make a connected strip
with no 2-by-2 square. Its total size is exactly the power d and
its height parity is the actual determinant sign established
in the preceding file. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSchurRibbonStrip
open D4FluxHalfBPSFermiSea
open D4FluxActualDressedAlternantPieri (raise)
open D4FluxActualSchurSignedPowerTransition
open D4FluxActualSchurCrossingParity
def endRow {N:ℕ} (m:GNO N) (d:ℕ) (i:Fin N):Fin N:=landing (fill m) i d
def result {N:ℕ} (m:GNO N) (d:ℕ) (i:Fin N) (h:Valid m d i):GNO N:=shiftedMagnetic m d i h
theorem result_row {N:ℕ} (m:GNO N) (d:ℕ) (i l:Fin N) (h:Valid m d i):
    (result m d i h).val l+l.val=
      raise (fill m).val d i (Fin.cycleIcc i (endRow m d i) l):=by
  have H:=congrArg (fun u:Occupation N=>u.val l) (shift_fill m d i h)
  change (result m d i h).val l+l.val=shifted m d i (Tuple.sort (shifted m d i) l) at H
  rw [show Tuple.sort (shifted m d i)=Fin.cycleIcc i (endRow m d i) from
    actual_sort_cycle (fill m) i d h] at H
  exact H
theorem outside_unchanged {N:ℕ} (m:GNO N) (d:ℕ) (i l:Fin N) (h:Valid m d i)
    (H : l < i ∨ endRow m d i < l):(result m d i h).val l=m.val l:=by
  have E:=result_row m d i l h
  have ij:i≤endRow m d i:=source_le_landing _ _ _
  rcases H with A|B
  · rw [Fin.cycleIcc_of_lt A] at E
    simp only [raise,if_neg A.ne,add_zero,fill] at E
    omega
  · rw [Fin.cycleIcc_of_gt B] at E
    have I:i<l:=lt_of_le_of_lt ij B
    simp only [raise,if_neg I.ne',add_zero,fill] at E
    omega
theorem intermediate_row {N:ℕ} (m:GNO N) (d:ℕ) (i l:Fin N) (h:Valid m d i)
    (H:i≤l) (L:l<endRow m d i):
    letI : NeZero N:=i.neZero
    (result m d i h).val l=m.val (l+1)+1:=by
  letI : NeZero N:=i.neZero
  have E:=result_row m d i l h
  rw [Fin.cycleIcc_of_ge_of_lt H L] at E
  have M:(l+1).val=l.val+1:=Fin.val_add_one_of_lt' (lt_of_le_of_lt (Nat.succ_le_of_lt L) (endRow m d i).isLt)
  have ne:l+1≠i:=by
    intro A
    have T:=congrArg Fin.val A
    rw [M] at T
    have H':i.val≤l.val:=H
    omega
  simp only [raise,if_neg ne,add_zero,fill] at E
  rw [M] at E
  omega
theorem terminal_row {N:ℕ} (m:GNO N) (d:ℕ) (i:Fin N) (h:Valid m d i):
    (result m d i h).val (endRow m d i)+(endRow m d i).val=m.val i+i.val+d:=by
  letI : NeZero N:=i.neZero
  have E:=result_row m d i (endRow m d i) h
  have J:i≤endRow m d i:=source_le_landing (fill m) i d
  rw [Fin.cycleIcc_of_last J] at E
  simpa [raise,fill] using E
theorem terminal_increases {N:ℕ} (m:GNO N) (d:ℕ) (i:Fin N) (h:Valid m d i)
    (hd:0<d):m.val (endRow m d i)<(result m d i h).val (endRow m d i):=by
  have E:=terminal_row m d i h
  let j:=endRow m d i
  by_cases e:j=i
  · change (result m d i h).val j+j.val=m.val i+i.val+d at E
    rw [e] at E
    change m.val j<(result m d i h).val j
    rw [e];omega
  · have ij:i<j:=lt_of_le_of_ne (source_le_landing (fill m) i d) (Ne.symm e)
    have L:=below_landing (fill m) i d h j ij le_rfl
    change m.val j+j.val<m.val i+i.val+d at L
    change (result m d i h).val j+j.val=m.val i+i.val+d at E
    change m.val j<(result m d i h).val j
    omega
theorem monotone_addition {N:ℕ} (m:GNO N) (d:ℕ) (i l:Fin N) (h:Valid m d i)
    (hd:0<d):m.val l≤(result m d i h).val l:=by
  by_cases A : l < i
  · rw [outside_unchanged m d i l h (Or.inl A)]
  · by_cases B : endRow m d i < l
    · rw [outside_unchanged m d i l h (Or.inr B)]
    · by_cases C:l=endRow m d i
      · subst l;exact (terminal_increases m d i h hd).le
      · letI : NeZero N:=i.neZero
        have L:l<endRow m d i:=lt_of_le_of_ne (le_of_not_gt B) C
        rw [intermediate_row m d i l h (le_of_not_gt A) L]
        have E:(l+1).val=l.val+1:=Fin.val_add_one_of_lt' (lt_of_le_of_lt (Nat.succ_le_of_lt L) (endRow m d i).isLt)
        have G:l≤l+1:=by change l.val≤(l+1).val;rw [E];omega
        exact (m.property G).trans (Nat.le_succ _)
def Added {N:ℕ} (m:GNO N) (d:ℕ) (i:Fin N) (h:Valid m d i)
    (l:Fin N) (c:ℕ):Prop:=m.val l≤c ∧ c<(result m d i h).val l
theorem exact_adjacent_overlap {N:ℕ} (m:GNO N) (d:ℕ) (i l:Fin N)
    (h:Valid m d i) (hd:0<d) (H:i≤l) (L:l<endRow m d i) (c:ℕ):
    letI : NeZero N:=i.neZero
    (Added m d i h l c ∧ Added m d i h (l+1) c)↔c=m.val (l+1):=by
  letI : NeZero N:=i.neZero
  have E:(l+1).val=l.val+1:=Fin.val_add_one_of_lt' (lt_of_le_of_lt (Nat.succ_le_of_lt L) (endRow m d i).isLt)
  have G:l<l+1:=by change l.val<(l+1).val;rw [E];omega
  have T:i≤l+1:=H.trans G.le
  have J:l+1≤endRow m d i:=by change (l+1).val<=(endRow m d i).val;rw [E];exact Nat.succ_le_of_lt L
  have I:=intermediate_row m d i l h H L
  have R:m.val (l+1)<(result m d i h).val (l+1):=by
    rcases eq_or_lt_of_le J with R|R
    · rw [R];exact terminal_increases m d i h hd
    · rw [intermediate_row m d i (l+1) h T R]
      have E':(l+1+1).val=(l+1).val+1:=
        Fin.val_add_one_of_lt' (lt_of_le_of_lt (Nat.succ_le_of_lt R) (endRow m d i).isLt)
      have M:l+1≤l+1+1:=by change (l+1).val≤(l+1+1).val;rw [E'];omega
      exact Nat.lt_succ_of_le (m.property M)
  have M:=m.property G.le
  unfold Added;rw [I]
  omega
theorem ribbon_box_count {N:ℕ} (m:GNO N) (d:ℕ) (i:Fin N)
    (h:Valid m d i) (hd:0<d):
    ∑l:Fin N,((result m d i h).val l-m.val l)=d:=by
  have E:=momentum_shift m d i h
  rw [←shift_fill m d i h,sum_occupied,sum_occupied] at E
  have H:boxes (result m d i h)=boxes m+d:=by unfold result;omega
  have G:∑l:Fin N,(result m d i h).val l=
      (∑l:Fin N,((result m d i h).val l-m.val l))+(∑l:Fin N,m.val l):=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro l _
    exact (Nat.sub_add_cancel (monotone_addition m d i l h hd)).symm
  change (∑l:Fin N,(result m d i h).val l)=(∑l:Fin N,m.val l)+d at H
  omega
end AdS4CFT3.D4FluxActualSchurRibbonStrip
#print axioms AdS4CFT3.D4FluxActualSchurRibbonStrip.exact_adjacent_overlap
#print axioms AdS4CFT3.D4FluxActualSchurRibbonStrip.ribbon_box_count
