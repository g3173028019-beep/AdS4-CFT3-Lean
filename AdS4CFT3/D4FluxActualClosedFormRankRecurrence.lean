import AdS4CFT3.D4FluxActualClosedFormBoundaryRanks

/-! # Unconditional all-degree recurrence of true closed/coclosed form ranks

Use the exact four-piece differential linear equivalence and
true homogeneous polynomial finite-dimensionality. For each
interior grade p=1,…,7 and all m≥0, the actual harmonic rank at
m+2 is the sum of the four actual joint-kernel ranks.
Together with the true degree-zero and degree-one cases and the
zero/top exterior boundaries, this determines all degrees and
grades independently of the usual spherical representation table. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualClosedFormRankRecurrence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open D4FluxActualAmbientExteriorForms (actual)
open D4FluxAmbientTangentialHarmonicFormLift (closedCoclosed homogeneous)
open D4FluxAmbientHarmonicFormSpaces (harmonic)
open D4FluxAmbientFormExactFirstOrderSplit (harmonicFischer splitFirst)
open D4FluxAmbientMixedHarmonicLift (mixedScale_nonzero)
open D4FluxActualFormHomogeneousShellRank (closed_finite)
open D4FluxActualFormHarmonicRank (scalar_harmonic_formula small_harmonic_eq)
open D4FluxActualClosedFormBoundaryRanks (degree_one_dc closed_degree_zero_rank grade_zero_rank grade_top_rank)

local instance closedFree (n p:ℕ):Module.Free ℂ (closedCoclosed actual (n:ℂ) (p:ℂ)):=
  Module.Free.of_divisionRing ℂ (↥(closedCoclosed actual (n:ℂ) (p:ℂ)))
def jointRank (n p:ℕ):ℕ:=Module.finrank ℂ (closedCoclosed actual (n:ℂ) (p:ℂ))
def harmonicRank (n p:ℕ):ℕ:=((n+7).choose 7-(n+5).choose 7)*(8:ℕ).choose p

theorem initial (p:ℕ):jointRank 0 p=(8:ℕ).choose p:=closed_degree_zero_rank p
theorem bottom (n:ℕ) (hn:0 < n):jointRank n 0=0:=grade_zero_rank n hn
theorem top (n:ℕ) (hn:0 < n):jointRank n 8=0:=grade_top_rank n hn

theorem second_order (m p:ℕ) (hp:1≤p) (hpmax:p≤7):
    harmonicRank (m+2) p=
      jointRank (m+2) p+jointRank (m+1) (p+1)+jointRank (m+1) (p-1)+jointRank m p:=by
  have hm:(m:ℂ)+4≠0:=by exact_mod_cast (show m+4≠0 by omega)
  have hpos:(m:ℂ)+2+(p:ℂ)≠0:=by exact_mod_cast (show m+2+p≠0 by omega)
  have hneg:(m:ℂ)+2+8-(p:ℂ)≠0:=by
    intro H
    have E:=congrArg Complex.re H
    simp at E
    have HP:(p:ℝ)≤7:=by exact_mod_cast hpmax
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have E:=(harmonicFischer actual (m:ℂ) (p:ℂ) hm (mixedScale_nonzero m p hp hpmax) hpos hneg).finrank_eq
  change Module.finrank ℂ (harmonic actual ((m:ℂ)+2) (p:ℂ))=
    Module.finrank ℂ ((closedCoclosed actual ((m:ℂ)+2) (p:ℂ) ×
      (closedCoclosed actual ((m:ℂ)+2-1) ((p:ℂ)+1) ×
       closedCoclosed actual ((m:ℂ)+2-1) ((p:ℂ)-1))) × closedCoclosed actual (m:ℂ) (p:ℂ)) at E
  rw [show (m:ℂ)+2-1=((m+1:ℕ):ℂ) by push_cast;ring,
    show (m:ℂ)+2=((m+2:ℕ):ℂ) by push_cast;ring,
    show (p:ℂ)+1=((p+1:ℕ):ℂ) by push_cast;ring,
    show (p:ℂ)-1=((p-1:ℕ):ℂ) by rw [Nat.cast_sub hp];norm_num] at E
  rw [scalar_harmonic_formula,Module.finrank_prod,Module.finrank_prod,Module.finrank_prod] at E
  unfold harmonicRank jointRank
  omega

theorem first_order (p:ℕ) (hp:1≤p) (hpmax:p≤7):
    harmonicRank 1 p=jointRank 1 p+jointRank 0 (p+1)+jointRank 0 (p-1):=by
  have hpos:(1:ℂ)+(p:ℂ)≠0:=by exact_mod_cast (show 1+p≠0 by omega)
  have hneg:(1:ℂ)+8-(p:ℂ)≠0:=by
    intro H
    have E:=congrArg Complex.re H
    simp at E
    have HP:(p:ℝ)≤7:=by exact_mod_cast hpmax
    linarith
  have E:=(splitFirst actual 1 (p:ℂ) hpos hneg).finrank_eq
  change Module.finrank ℂ (D4FluxAmbientFormExactDCSplit.dcKernel actual 1 (p:ℂ))=
    Module.finrank ℂ (closedCoclosed actual 1 (p:ℂ) ×
      (closedCoclosed actual ((1:ℂ)-1) ((p:ℂ)+1) × closedCoclosed actual ((1:ℂ)-1) ((p:ℂ)-1))) at E
  rw [degree_one_dc,show (1:ℂ)-1=0 by norm_num,
    show (p:ℂ)+1=((p+1:ℕ):ℂ) by push_cast;ring,
    show (p:ℂ)-1=((p-1:ℕ):ℂ) by rw [Nat.cast_sub hp];norm_num] at E
  change Module.finrank ℂ (harmonic actual ((1:ℕ):ℂ) (p:ℂ))=
    Module.finrank ℂ (closedCoclosed actual ((1:ℕ):ℂ) (p:ℂ) ×
      (closedCoclosed actual ((0:ℕ):ℂ) ((p+1:ℕ):ℂ) × closedCoclosed actual ((0:ℕ):ℂ) ((p-1:ℕ):ℂ))) at E
  rw [scalar_harmonic_formula,Module.finrank_prod,Module.finrank_prod] at E
  unfold harmonicRank jointRank
  omega

/-- This recursion has a unique solution over the eight physical
exterior grades, once the actual initial and boundary conditions
are fixed. It is enough to verify a proposed closed formula against
these exact equations rather than assume its physical dimension. -/
theorem rank_unique (candidate:ℕ→ℕ→ℕ)
    (h0:∀p≤8,candidate 0 p=(8:ℕ).choose p)
    (hb:∀n,0 < n→candidate n 0=0)
    (ht:∀n,0 < n→candidate n 8=0)
    (h1:∀p,1≤p→p≤7→harmonicRank 1 p=candidate 1 p+candidate 0 (p+1)+candidate 0 (p-1))
    (h2:∀m p,1≤p→p≤7→harmonicRank (m+2) p=
      candidate (m+2) p+candidate (m+1) (p+1)+candidate (m+1) (p-1)+candidate m p):
    ∀n p,p≤8→jointRank n p=candidate n p:=by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n IH=>
    intro p hp
    rcases n with _|n
    · rw [initial,h0 p hp]
    · by_cases H0:p=0
      · subst p;rw [bottom _ (by omega),hb _ (by omega)]
      by_cases H8:p=8
      · subst p;rw [top _ (by omega),ht _ (by omega)]
      have hp1:1≤p:=by omega
      have hp7:p≤7:=by omega
      rcases n with _|m
      · have A:=first_order p hp1 hp7
        have B:=h1 p hp1 hp7
        rw [IH 0 (by omega) (p+1) (by omega),IH 0 (by omega) (p-1) (by omega)] at A
        change jointRank 1 p=candidate 1 p
        omega
      · have A:=second_order m p hp1 hp7
        have B:=h2 m p hp1 hp7
        rw [IH (m+1) (by omega) (p+1) (by omega),
          IH (m+1) (by omega) (p-1) (by omega),IH m (by omega) p hp] at A
        change jointRank (m+2) p=candidate (m+2) p
        omega
end D4FluxActualClosedFormRankRecurrence
#print axioms AdS4CFT3.D4FluxActualClosedFormRankRecurrence.second_order
#print axioms AdS4CFT3.D4FluxActualClosedFormRankRecurrence.rank_unique
