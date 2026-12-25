import AdS4CFT3.D4FluxCompleteIndexFiniteSum
import Mathlib.Data.Fin.Tuple.Sort

/-! # First magnetic threshold in the exact finite-rank ordinary index

At twice-degree D<k, the entire coefficient is exactly the zero
monopole Haar integral, with no dependence on the Chern--Simons
level. A non-diagonal *Weyl spectrum* needs D≥k+4, not just D≥4:
equal total flux forces a positive even vacuum energy while at
least one nonzero magnetic coordinate must also be dressed. Below
this improved bound the *single* Weyl-chamber sum over matched
cocharacters is exact; no second independent node sum survives. -/
noncomputable section
namespace AdS4CFT3.D4FluxIndexPerturbativeWindow
open D4FluxNonabelianOrdinaryIndexShell (Flux singletPhase)
open D4FluxNonabelianHolonomyShell (projected)
open D4FluxNonabelianMagneticWindow (size sector)
open D4FluxCompleteIndexFiniteSum
open D4FluxBareCasimirCuts (epsilon)
open D4FluxBareCasimirMatching (matched match_iff)
theorem same {n:ℕ} (m:Flux n):epsilon m m=0:=(match_iff m m).2 ⟨1,fun _=>rfl⟩
theorem diagonal {n:ℕ} (D k:ℕ) (m:Flux n) (r s:ℂ):
    atDegree D k m m r s=projected D k m m r s := by simp [atDegree,same]
theorem free_phase (n k:ℕ):singletPhase k (0:Flux n) 0=0 := by
  funext c;rcases c with ⟨b,i⟩;cases b <;>simp [singletPhase]
theorem perturbative (n k D:ℕ) [NeZero k] (K:D<k) (r s:ℂ):
    full n k D r s=projected D 0 (0:Flux n) 0 r s := by
  classical
  unfold full
  rw [tsum_eq_single (0:Sector n)]
  · have ord:Antitone (0:Flux n):=antitone_const
    simp only [summand,Prod.fst_zero,Prod.snd_zero,ord,and_self,ite_true,diagonal,projected,free_phase]
  · intro z ne;unfold summand;split_ifs
    · apply forbidden_below_level k D K;by_contra! e;exact ne (Prod.ext e.1 e.2)
    · rfl
theorem level_independent (n k l D:ℕ) [NeZero k] [NeZero l] (K:D<k) (L:D<l) (r s:ℂ):
    full n k D r s=full n l D r s := by rw [perturbative n k D K,perturbative n l D L]
theorem separated {n:ℕ} (k D:ℕ) [NeZero k] (m t:Flux n) (r s:ℂ) (A:atDegree D k m t r s≠0)
    (N:¬matched m t):k+4≤D := by
  have E:=D4FluxBareCasimirChargeGap.trace_matched_gap (center D k m t r s A) N
  have B (x:ℤ) (h:x≠0) (c:(k:ℤ)*|x|+2*epsilon m t≤D):k+4≤D:=by
    have g:1≤|x|:=by have :=abs_pos.mpr h;omega
    have p:=mul_le_mul_of_nonneg_left g (Nat.cast_nonneg k:0≤(k:ℤ));omega
  by_cases e:m=0
  · have t0:t≠0:=by rintro rfl;subst m;exact N ⟨1,fun _=>rfl⟩
    obtain ⟨i,h⟩:∃i,t i≠0:=by simpa [funext_iff] using t0
    exact B (t i) h (cutoff D k m t r s A i).2
  · obtain ⟨i,h⟩:∃i,m i≠0:=by simpa [funext_iff] using e
    exact B (m i) h (cutoff D k m t r s A i).1
theorem chamber_identity {n:ℕ} {m t:Flux n} (M:Antitone m) (T:Antitone t) (E:matched m t):m=t := by
  obtain ⟨π,h⟩:=E
  have F:t ∘ π=m:=funext h
  have P:Antitone (t ∘ π):=F ▸ M
  exact F.symm.trans (Tuple.unique_antitone (σ:=π) (τ:=1) P T)
theorem high_cost {n:ℕ} (D k:ℕ) [NeZero k] (r s:ℂ) (z:Sector n) (L:D<k+4)
    (N:z.1≠z.2):summand D k r s z=0 := by
  unfold summand;split_ifs with H
  · by_contra A;apply (not_le_of_gt L)
    exact separated k D z.1 z.2 r s A (fun p=>N (chamber_identity H.1 H.2 p))
  · rfl
open Classical in
theorem single_chamber (n k D:ℕ) [NeZero k] (r s:ℂ) (L:D<k+4):
    full n k D r s=∑m∈exactWindow n k D,if Antitone m then projected D k m m r s else 0 := by
  classical
  rw [all_sectors,exactBox,Finset.sum_product]
  apply Finset.sum_congr rfl;intro m hm
  rw [Finset.sum_eq_single m]
  · simp [summand,diagonal]
  · intro t _ ne;exact high_cost D k r s (m,t) L (Ne.symm ne)
  · intro absent;exact (absent hm).elim
theorem matched_cost {n:ℕ} (D k:ℕ) (m:Flux n) (r s:ℂ) (H:atDegree D k m m r s≠0):
    (k:ℤ)*size m≤D := by
  rw [diagonal] at H;have h:=sector D k m m r s H;linarith
end AdS4CFT3.D4FluxIndexPerturbativeWindow
#print axioms AdS4CFT3.D4FluxIndexPerturbativeWindow.perturbative
#print axioms AdS4CFT3.D4FluxIndexPerturbativeWindow.single_chamber
