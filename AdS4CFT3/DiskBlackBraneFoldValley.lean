import AdS4CFT3.DiskBlackBraneFoldedStack

/-!
# Optical warp gap is a single valley along every black-brane vertical

A comparison of two heights on the same side of the disk is needed for
negative-orientation sheets. Nonnegativity of each sheet's gap alone
does not suffice. The derivative has sign z−h, so every exterior ordered
degree-one fold stack has nonnegative net optical mismatch.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem optical_gap_below {M l h a b : ℝ} (hM : 0≤M) (L : l∈exteriorHeight M) (H : h∈exteriorHeight M)
    (A : a∈exteriorHeight M) (B : b∈exteriorHeight M) (ab : a≤b) (bh : b≤h) :
    heightRemainder M l h b≤heightRemainder M l h a := by
  rcases eq_or_lt_of_le ab with e|less
  · rw [e]
  have ex {x} (hx : x∈Icc a b) : x∈exteriorHeight M := exteriorHeight_interval hM A B (by rwa [uIcc_of_le ab])
  have mono : StrictAntiOn (heightRemainder M l h) (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x hx=>(heightRemainder_d hM L (ex hx)).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; have E := ex (Ioo_subset_Icc_self hx)
    rw [(heightRemainder_d (h:=h) hM L E).deriv]
    exact mul_neg_of_pos_of_neg (opticalDensity_pos E.1 E.2) (sub_neg.mpr (warpSlope_lt hM E.1 (hx.2.trans_le bh) H.2))
  exact (mono ⟨le_rfl,ab⟩ ⟨ab,le_rfl⟩ less).le

theorem optical_gap_above {M l h a b : ℝ} (hM : 0≤M) (L : l∈exteriorHeight M) (H : h∈exteriorHeight M)
    (A : a∈exteriorHeight M) (B : b∈exteriorHeight M) (ha : h≤a) (ab : a≤b) :
    heightRemainder M l h a≤heightRemainder M l h b := by
  rcases eq_or_lt_of_le ab with e|less
  · rw [e]
  have ex {x} (hx : x∈Icc a b) : x∈exteriorHeight M := exteriorHeight_interval hM A B (by rwa [uIcc_of_le ab])
  have mono : StrictMonoOn (heightRemainder M l h) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x hx=>(heightRemainder_d hM L (ex hx)).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; have E := ex (Ioo_subset_Icc_self hx)
    rw [(heightRemainder_d (h:=h) hM L E).deriv]
    exact mul_pos (opticalDensity_pos E.1 E.2) (sub_pos.mpr (warpSlope_lt hM H.1 (ha.trans_lt hx.1) E.2))
  exact (mono ⟨le_rfl,ab⟩ ⟨ab,le_rfl⟩ less).le

theorem optical_stack_gap {X : Type*} {M l h : ℝ} {z : X→ℝ} {t : SheetStack X}
    (hM : 0≤M) (L : l∈exteriorHeight M) (H : h∈exteriorHeight M)
    (Z : ∀x,z x∈exteriorHeight M) (ord : t.ordered z) :
    0≤t.signed (fun x=>heightRemainder M l h (z x)) := by
  have E (s : SheetStack X) : s.all (fun x=>0≤heightRemainder M l h (z x)) := by
    induction s with
    | single x => exact heightRemainder_nonneg hM L H (Z x)
    | prepend x y t K => exact ⟨heightRemainder_nonneg hM L H (Z x),heightRemainder_nonneg hM L H (Z y),K⟩
  exact SheetStack.valley_signed_nonneg (h:=h) ord (E t) (fun a b=>optical_gap_below hM L H (Z a) (Z b))
    (fun a b=>optical_gap_above hM L H (Z a) (Z b))

#print axioms optical_stack_gap
end AdS4CFT3.DiskThermal.BlackBrane
