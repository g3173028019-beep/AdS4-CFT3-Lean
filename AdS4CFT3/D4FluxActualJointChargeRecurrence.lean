import AdS4CFT3.D4FluxActualChargedFischerSplit

/-! # Exact all-degree charged joint kernel dimension recursion

The unrestricted physical joint-kernel recurrence extends
to each integer Hopf character separately. Its initial
data count the true null coframe subsets in polynomial degree
zero; the two outer form grades vanish for every positive
degree. In degree one the mixed derivative is zero, so only
the two independent first derivative images are subtracted.
For all higher degrees the genuine four-piece Fischer
equivalence determines the multiplicity recursively. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualJointChargeRecurrence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open D4FluxActualAmbientExteriorForms (actual)
open D4FluxAmbientTangentialHarmonicFormLift (closedCoclosed homogeneous)
open D4FluxAmbientHarmonicFormSpaces (harmonic)
open D4FluxActualFormHomogeneousShellRank (closed_finite)
open D4FluxActualFormHarmonicRank (harmonic_finite)
open D4FluxActualChargedHarmonicRank (charged charged_finite harmon harmonic_charge_rank)
open D4FluxActualChargedFischerSplit (Joint Double Harm Pair harmonicChargeFischer firstChargeEquiv)
open D4FluxActualNullFormGradedShell (shell shell_rank ShellLabel)
open D4FluxAmbientMixedHarmonicLift (mixedScale_nonzero)
open D4FluxActualClosedFormBoundaryRanks (closed_degree_zero grade_zero_closed grade_top_closed degree_one_dc)

def jointRank (n p:ℕ) (q:ℤ):ℕ:=Module.finrank ℂ (Joint (n:ℂ) (p:ℂ) q)
def harmonicRank (n p:ℕ) (q:ℤ):ℕ:=Fintype.card (ShellLabel n p q)-
      (if n < 2 then 0 else Fintype.card (ShellLabel (n-2) p q))
local instance jointFree (n p:ℕ) (q:ℤ):Module.Free ℂ (Joint (n:ℂ) (p:ℂ) q):=
  Module.Free.of_divisionRing ℂ (↥(Joint (n:ℂ) (p:ℂ) q))
theorem harmonic_dim (n p:ℕ) (q:ℤ):
    Module.finrank ℂ (Harm (n:ℂ) (p:ℂ) q)=harmonicRank n p q:=
  harmonic_charge_rank n p q
theorem initial (p:ℕ) (q:ℤ):jointRank 0 p q=Fintype.card (ShellLabel 0 p q):=by
  change Module.finrank ℂ (charged (closedCoclosed actual 0 (p:ℂ)) q)=_
  rw [closed_degree_zero]
  unfold charged
  exact shell_rank 0 p q
theorem bottom (n:ℕ) (q:ℤ) (hn:0 < n):jointRank n 0 q=0:=by
  have H:Joint (n:ℂ) 0 q=⊥:=by
    apply le_antisymm
    · intro T hT
      rw [grade_zero_closed hn hT.1]
      exact Submodule.zero_mem _
    · exact bot_le
  unfold jointRank
  rw [Nat.cast_zero,H,finrank_bot]
theorem top (n:ℕ) (q:ℤ) (hn:0 < n):jointRank n 8 q=0:=by
  have H:Joint (n:ℂ) 8 q=⊥:=by
    apply le_antisymm
    · intro T hT
      rw [grade_top_closed hn hT.1]
      exact Submodule.zero_mem _
    · exact bot_le
  unfold jointRank
  rw [Nat.cast_ofNat,H,finrank_bot]
theorem second_order (m p:ℕ) (q:ℤ) (hp:1≤p) (hpmax:p≤7):
    harmonicRank (m+2) p q=jointRank (m+2) p q+
      jointRank (m+1) (p+1) q+jointRank (m+1) (p-1) q+jointRank m p q:=by
  have hm:(m:ℂ)+4≠0:=by exact_mod_cast (show m+4≠0 by omega)
  have hpos:(m:ℂ)+2+(p:ℂ)≠0:=by exact_mod_cast (show m+2+p≠0 by omega)
  have hneg:(m:ℂ)+2+8-(p:ℂ)≠0:=by
    intro H
    have E:=congrArg Complex.re H
    simp at E
    have HP:(p:ℝ)≤7:=by exact_mod_cast hpmax
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have E:=(harmonicChargeFischer (m:ℂ) (p:ℂ) q hm (mixedScale_nonzero m p hp hpmax) hpos hneg).finrank_eq
  change Module.finrank ℂ (Harm ((m:ℂ)+2) (p:ℂ) q)=
    Module.finrank ℂ ((Joint ((m:ℂ)+2) (p:ℂ) q ×
      (Joint ((m:ℂ)+2-1) ((p:ℂ)+1) q ×Joint ((m:ℂ)+2-1) ((p:ℂ)-1) q))×
      Joint (m:ℂ) (p:ℂ) q) at E
  rw [show (m:ℂ)+2-1=((m+1:ℕ):ℂ) by push_cast;ring,
    show (m:ℂ)+2=((m+2:ℕ):ℂ) by push_cast;ring,
    show (p:ℂ)+1=((p+1:ℕ):ℂ) by push_cast;ring,
    show (p:ℂ)-1=((p-1:ℕ):ℂ) by rw [Nat.cast_sub hp];norm_num] at E
  rw [harmonic_dim,Module.finrank_prod,Module.finrank_prod,Module.finrank_prod] at E
  unfold jointRank
  omega

theorem first_order (p:ℕ) (q:ℤ) (hp:1≤p) (hpmax:p≤7):
    harmonicRank 1 p q=jointRank 1 p q+jointRank 0 (p+1) q+jointRank 0 (p-1) q:=by
  have hpos:(1:ℂ)+(p:ℂ)≠0:=by exact_mod_cast (show 1+p≠0 by omega)
  have hneg:(1:ℂ)+8-(p:ℂ)≠0:=by
    intro H
    have E:=congrArg Complex.re H
    simp at E
    have HP:(p:ℝ)≤7:=by exact_mod_cast hpmax
    linarith
  have E:=(firstChargeEquiv 1 (p:ℂ) q hpos hneg).finrank_eq
  change Module.finrank ℂ (Double 1 (p:ℂ) q)=
    Module.finrank ℂ (Joint 1 (p:ℂ) q ×
      (Joint ((1:ℂ)-1) ((p:ℂ)+1) q ×Joint ((1:ℂ)-1) ((p:ℂ)-1) q)) at E
  have DC:Double 1 (p:ℂ) q=Harm 1 (p:ℂ) q:=by
    change charged (D4FluxAmbientFormExactDCSplit.dcKernel actual 1 (p:ℂ)) q=charged (harmonic actual 1 (p:ℂ)) q
    rw [degree_one_dc]
  rw [DC,show (1:ℂ)-1=0 by norm_num,
    show (p:ℂ)+1=((p+1:ℕ):ℂ) by push_cast;ring,
    show (p:ℂ)-1=((p-1:ℕ):ℂ) by rw [Nat.cast_sub hp];norm_num] at E
  change Module.finrank ℂ (Harm ((1:ℕ):ℂ) (p:ℂ) q)=
    Module.finrank ℂ (Joint ((1:ℕ):ℂ) (p:ℂ) q ×
      (Joint ((0:ℕ):ℂ) ((p+1:ℕ):ℂ) q ×Joint ((0:ℕ):ℂ) ((p-1:ℕ):ℂ) q)) at E
  rw [harmonic_dim,Module.finrank_prod,Module.finrank_prod] at E
  unfold jointRank
  omega
theorem rank_unique (q:ℤ) (candidate:ℕ→ℕ→ℕ)
    (h0:∀p≤8,candidate 0 p=Fintype.card (ShellLabel 0 p q))
    (hb:∀n,0 < n→candidate n 0=0)
    (ht:∀n,0 < n→candidate n 8=0)
    (h1:∀p,1≤p→p≤7→harmonicRank 1 p q=candidate 1 p+candidate 0 (p+1)+candidate 0 (p-1))
    (h2:∀m p,1≤p→p≤7→harmonicRank (m+2) p q=
      candidate (m+2) p+candidate (m+1) (p+1)+candidate (m+1) (p-1)+candidate m p):
    ∀n p,p≤8→jointRank n p q=candidate n p:=by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n IH=>
    intro p hp
    rcases n with _|n
    · rw [initial,h0 p hp]
    · by_cases H0:p=0
      · subst p;rw [bottom _ _ (by omega),hb _ (by omega)]
      by_cases H8:p=8
      · subst p;rw [top _ _ (by omega),ht _ (by omega)]
      have hp1:1≤p:=by omega
      have hp7:p≤7:=by omega
      rcases n with _|m
      · have A:=first_order p q hp1 hp7
        have B:=h1 p hp1 hp7
        rw [IH 0 (by omega) (p+1) (by omega),IH 0 (by omega) (p-1) (by omega)] at A
        change jointRank 1 p q=candidate 1 p
        omega
      · have A:=second_order m p q hp1 hp7
        have B:=h2 m p hp1 hp7
        rw [IH (m+1) (by omega) (p+1) (by omega),
          IH (m+1) (by omega) (p-1) (by omega),IH m (by omega) p hp] at A
        change jointRank (m+2) p q=candidate (m+2) p
        omega
end D4FluxActualJointChargeRecurrence
#print axioms AdS4CFT3.D4FluxActualJointChargeRecurrence.second_order
#print axioms AdS4CFT3.D4FluxActualJointChargeRecurrence.rank_unique
