import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic

/-!
# Finite real one-root-per-following-band cardinality

A pure finite-set theorem: for two disjoint finite real
spectra D,R, exactly one R frequency in the interval
immediately following each d in D (including the final
unbounded interval) gives |R above min D|=|D|. This is a
reusable real ordering lemma, separating the spectral
counting combinatorics from the actual Einstein-KG BF
boundary-value and Weyl-pole analysis.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set

def followingHomogeneousBand (D:Finset ℝ) (d r:ℝ):Prop:=
  d < r ∧ ∀ e ∈ D, d < e → r < e

theorem following_homogeneous_bands_disjoint {D:Finset ℝ} {d e r:ℝ}
    (hd:d∈D) (he:e∈D) (A:followingHomogeneousBand D d r)
    (B:followingHomogeneousBand D e r):d=e:=by
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact (A.2 e he h).not_ge B.1.le
  · exact (B.2 d hd h).not_ge A.1.le

theorem disjoint_real_spectrum_card_split (D R:Finset ℝ)
    (disj:Disjoint D R) (hne:D.Nonempty):
    R.card=(R.filter (fun r=>r<D.min' hne)).card+(R.filter (fun r=>D.min' hne<r)).card:=by
  classical
  let d₀:=D.min' hne
  let A:=R.filter (fun r=>r<d₀)
  let H:=R.filter (fun r=>d₀<r)
  have nd:d₀∉R:=fun n=>Finset.disjoint_left.mp disj (Finset.min'_mem D hne) n
  have eq:A∪H=R:=by
    apply Finset.ext
    intro r
    rw [Finset.mem_union,Finset.mem_filter,Finset.mem_filter]
    constructor
    · rintro (⟨hr,_⟩|⟨hr,_⟩);exact hr;exact hr
    · intro hr
      have ne:r≠d₀:=fun h=>nd (h ▸ hr)
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact Or.inl ⟨hr,lt⟩
      · exact Or.inr ⟨hr,gt⟩
  have sep:Disjoint A H:=by
    apply Finset.disjoint_left.mpr
    intro r a h
    exact ((Finset.mem_filter.mp a).2).not_ge ((Finset.mem_filter.mp h).2).le
  change R.card=A.card+H.card
  rw [←eq,Finset.card_union_of_disjoint sep]

theorem real_spectral_finset_card_one {R:Finset ℝ} {P:ℝ→Prop}
    (read:∀r:ℝ,r∈R↔P r) (H:∃!r:ℝ,P r):R.card=1:=by
  obtain ⟨r,pr,h⟩:=H
  have eq:R={r}:=by
    ext t
    rw [Finset.mem_singleton,read]
    exact ⟨h t,fun e=>e.symm ▸ pr⟩
  rw [eq,Finset.card_singleton]

#print axioms disjoint_real_spectrum_card_split
end AdS4CFT3.Scalar.Thermal.Homogeneous
