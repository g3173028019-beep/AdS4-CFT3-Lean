import AdS4CFT3.D4FluxActualFormCartanFirstFischer
import AdS4CFT3.D4FluxActualClosedFormBoundaryRanks

/-! # Exact all-grade all-degree Cartan closed/coclosed rank recurrence

The actual unrestricted homogeneous de Rham four-piece
Fischer splitting has been restricted to the original
four independent generator weights. The independently
counted full-weight harmonic ranks give an exact
recurrence for all dimensions of the genuine joint
closed/coclosed kernels, with true degree-zero,
degree-one and zero/top exterior boundaries. This
does not assume any SO(8) branching table.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanJointRank
open D4FluxActualFormCartanFirstFischer (true_form_first_fischer true_form_Cartan_fischer)
open D4FluxActualFormCartanDoubleFischer (Joint Harm Double Pair)
open D4FluxActualFormCartanGenerator (formCartan)
open D4FluxActualFormCartanHarmonicRank (formHarmMultiplicity formCartanHarm exact_form_cartan_harmonic_rank)
open D4FluxActualFormCartanShellRank (formShellMultiplicity formCartanShell exact_form_cartan_shell_rank)
open D4FluxActualClosedFormBoundaryRanks (closed_degree_zero degree_one_dc grade_zero_closed grade_top_closed)
open D4FluxAmbientMixedHarmonicLift (mixedScale_nonzero)
open D4FluxActualAmbientExteriorForms (actual)
open D4FluxAmbientTangentialHarmonicFormLift (closedCoclosed)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def jointCartanRank (n p:ℕ) (q:Fin 4→ℤ):ℕ:=Module.finrank ℂ (Joint (n:ℂ) (p:ℂ) q)

theorem true_cartan_joint_initial (p:ℕ) (q:Fin 4→ℤ):
    jointCartanRank 0 p q=formShellMultiplicity 0 p q:=by
  unfold jointCartanRank Joint
  rw [Nat.cast_zero,closed_degree_zero]
  exact exact_form_cartan_shell_rank 0 p q

theorem true_cartan_joint_bottom (n:ℕ) (hn:0<n) (q:Fin 4→ℤ):jointCartanRank n 0 q=0:=by
  have E:Joint (n:ℂ) 0 q=⊥:=by
    apply le_antisymm _ bot_le
    intro T H
    exact grade_zero_closed hn H.1
  unfold jointCartanRank
  rw [Nat.cast_zero,E,finrank_bot]

theorem true_cartan_joint_top (n:ℕ) (hn:0<n) (q:Fin 4→ℤ):jointCartanRank n 8 q=0:=by
  have E:Joint (n:ℂ) 8 q=⊥:=by
    apply le_antisymm _ bot_le
    intro T H
    exact grade_top_closed hn H.1
  unfold jointCartanRank
  rw [show ((8:ℕ):ℂ)=8 by norm_num,E,finrank_bot]

theorem true_cartan_joint_first (p:ℕ) (hp:1≤p) (hpmax:p≤7) (q:Fin 4→ℤ):
    formHarmMultiplicity 1 p q=jointCartanRank 1 p q+jointCartanRank 0 (p+1) q+jointCartanRank 0 (p-1) q:=by
  have hpos:(1:ℂ)+(p:ℂ)≠0:=by exact_mod_cast (show 1+p≠0 by omega)
  have hneg:(1:ℂ)+8-(p:ℂ)≠0:=by
    intro W
    have E:=congrArg Complex.re W
    simp at E
    have P:(p:ℝ)≤7:=by exact_mod_cast hpmax
    linarith
  have E:=(true_form_first_fischer 1 (p:ℂ) q hpos hneg).finrank_eq
  change Module.finrank ℂ (Double 1 (p:ℂ) q)=Module.finrank ℂ
    (Joint 1 (p:ℂ) q×(Joint (1-1) ((p:ℂ)+1) q×Joint (1-1) ((p:ℂ)-1) q)) at E
  have D:Double 1 (p:ℂ) q=Harm 1 (p:ℂ) q:=by
    unfold Double Harm
    rw [degree_one_dc]
  rw [D,show (1:ℂ)-1=0 by norm_num,
    show (p:ℂ)+1=((p+1:ℕ):ℂ) by push_cast;ring,show (p:ℂ)-1=((p-1:ℕ):ℂ) by rw [Nat.cast_sub hp];norm_num] at E
  change Module.finrank ℂ (formCartanHarm 1 p q)=Module.finrank ℂ
    (Joint ((1:ℕ):ℂ) (p:ℂ) q×(Joint ((0:ℕ):ℂ) ((p+1:ℕ):ℂ) q×Joint ((0:ℕ):ℂ) ((p-1:ℕ):ℂ) q)) at E
  rw [exact_form_cartan_harmonic_rank,Module.finrank_prod,Module.finrank_prod] at E
  unfold jointCartanRank
  omega

theorem true_cartan_joint_second (m p:ℕ) (hp:1≤p) (hpmax:p≤7) (q:Fin 4→ℤ):
    formHarmMultiplicity (m+2) p q=
      jointCartanRank (m+2) p q+jointCartanRank (m+1) (p+1) q+jointCartanRank (m+1) (p-1) q+jointCartanRank m p q:=by
  have hm:(m:ℂ)+4≠0:=by exact_mod_cast (show m+4≠0 by omega)
  have hpos:(m:ℂ)+2+(p:ℂ)≠0:=by exact_mod_cast (show m+2+p≠0 by omega)
  have hneg:(m:ℂ)+2+8-(p:ℂ)≠0:=by
    intro W
    have E:=congrArg Complex.re W
    simp at E
    have P:(p:ℝ)≤7:=by exact_mod_cast hpmax
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have E:=(true_form_Cartan_fischer (m:ℂ) (p:ℂ) q hm (mixedScale_nonzero m p hp hpmax) hpos hneg).finrank_eq
  change Module.finrank ℂ (Harm ((m:ℂ)+2) (p:ℂ) q)=Module.finrank ℂ
    ((Joint ((m:ℂ)+2) (p:ℂ) q×(Joint ((m:ℂ)+2-1) ((p:ℂ)+1) q×Joint ((m:ℂ)+2-1) ((p:ℂ)-1) q))×Joint (m:ℂ) (p:ℂ) q) at E
  rw [show (m:ℂ)+2-1=((m+1:ℕ):ℂ) by push_cast;ring,
    show (m:ℂ)+2=((m+2:ℕ):ℂ) by push_cast;ring,
    show (p:ℂ)+1=((p+1:ℕ):ℂ) by push_cast;ring,
    show (p:ℂ)-1=((p-1:ℕ):ℂ) by rw [Nat.cast_sub hp];norm_num] at E
  change Module.finrank ℂ (formCartanHarm (m+2) p q)=_ at E
  rw [exact_form_cartan_harmonic_rank,Module.finrank_prod,Module.finrank_prod,Module.finrank_prod] at E
  unfold jointCartanRank
  omega

def jointCartanMultiplicity (q:Fin 4→ℤ):ℕ→ℕ→ℕ
  | 0,p=>formShellMultiplicity 0 p q
  | 1,p=>if p=0∨p=8 then 0 else formHarmMultiplicity 1 p q-
      (jointCartanMultiplicity q 0 (p+1)+jointCartanMultiplicity q 0 (p-1))
  | m+2,p=>if p=0∨p=8 then 0 else formHarmMultiplicity (m+2) p q-
      (jointCartanMultiplicity q (m+1) (p+1)+jointCartanMultiplicity q (m+1) (p-1)+jointCartanMultiplicity q m p)

theorem exact_joint_cartan_rank (q:Fin 4→ℤ) (n p:ℕ) (hp:p≤8):
    jointCartanRank n p q=jointCartanMultiplicity q n p:=by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n IH=>
    rcases n with _|n
    · exact true_cartan_joint_initial p q
    · by_cases H0:p=0
      · subst p
        have E:=true_cartan_joint_bottom (n+1) (by omega) q
        cases n <;>simp [jointCartanMultiplicity,E]
      · by_cases H8:p=8
        · subst p
          have E:=true_cartan_joint_top (n+1) (by omega) q
          cases n <;>simp [jointCartanMultiplicity,E]
        · have hp1:1≤p:=by omega
          have hp7:p≤7:=by omega
          rcases n with _|m
          · have E:=true_cartan_joint_first p hp1 hp7 q
            rw [IH 0 (by omega) (p+1) (by omega),IH 0 (by omega) (p-1) (by omega)] at E
            rw [jointCartanMultiplicity,if_neg (by tauto)]
            omega
          · have E:=true_cartan_joint_second m p hp1 hp7 q
            rw [IH (m+1) (by omega) (p+1) (by omega),IH (m+1) (by omega) (p-1) (by omega),IH m (by omega) p hp] at E
            rw [jointCartanMultiplicity,if_neg (by tauto)]
            omega

end D4FluxActualFormCartanJointRank
#print axioms AdS4CFT3.D4FluxActualFormCartanJointRank.exact_joint_cartan_rank
