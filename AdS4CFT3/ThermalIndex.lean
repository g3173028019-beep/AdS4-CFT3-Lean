import AdS4CFT3.ThermalPacketGrowth
import AdS4CFT3.ThermalRobinBend

/-! The sign of the true Euclidean Matsubara mixed boundary Hessian and
the principal-branch phase of its Gaussian relative determinant. Time is
normalized so the smooth Euclidean circle has length 2π. No statement
about a nonlinear decay rate or the (divergent) real log determinant. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def thermalHess (s κ:ℝ)(n:ℤ)(k:ℝ):ℝ:=κ-euclidRobin s k |(n:ℝ)|
def modePhase (s κ ref:ℝ)(n:ℤ)(k:ℝ):ℝ:=(Complex.log ((thermalHess s κ n k/thermalHess s ref n k:ℝ):ℂ)).im
def phaseTrace (s κ ref:ℝ):ℝ:=1/(4*Real.pi)*∑' n:ℤ,∫k in Ioi (0:ℝ),plWeight k*modePhase s κ ref n k
def indexCut (s δ:ℝ):ℝ:=open Classical in if H:∃k:ℝ,0<k ∧ euclidRobin s k 0=criticalRobin s-δ then H.choose else 0
def indexVol (p:ℝ):ℝ:=∫k in (0:ℝ)..p,plWeight k
lemma indexCut_spec {s δ:ℝ}(S:0<s)(U:s<1)(D:0<δ):0 < indexCut s δ ∧ euclidRobin s (indexCut s δ) 0=criticalRobin s-δ:=by
  classical
  have H:∃k:ℝ,0<k ∧ euclidRobin s k 0=criticalRobin s-δ:=(momentum_cross S U (show criticalRobin s-δ<criticalRobin s by linarith)).exists
  unfold indexCut;rw[dif_pos H];exact H.choose_spec
lemma mat_bound {s:ℝ}(S:0<s)(U:s<1)(n:ℤ){k:ℝ}(K:0≤k):euclidRobin s k |(n:ℝ)|≤criticalRobin s:=by
  have A:= (momentum_strict S U (abs_nonneg (n:ℝ))).antitoneOn (show (0:ℝ)∈Ici (0:ℝ) from (le_refl (0:ℝ))) K K
  have B:= (mode_euclid_strict S U 0).antitoneOn (show (0:ℝ)∈Ici (0:ℝ) from (le_refl (0:ℝ))) (abs_nonneg (n:ℝ)) (abs_nonneg (n:ℝ))
  exact A.trans (B.trans_eq (euclid_edge _ _))
lemma mat_excited {s:ℝ}(S:0<s)(U:s<1){n:ℤ}(N:n≠0){k:ℝ}(K:0≤k):euclidRobin s k |(n:ℝ)|≤euclidRobin s 0 1:=by
  have Z:0 < |n|:=abs_pos.mpr N;have Y:(1:ℤ)≤|n|:=by omega
  have H:(1:ℝ)≤|(n:ℝ)|:=by exact_mod_cast Y
  exact ((momentum_strict S U (abs_nonneg (n:ℝ))).antitoneOn (show (0:ℝ)∈Ici (0:ℝ) from (le_refl (0:ℝ))) K K).trans
    ((mode_euclid_strict S U 0).antitoneOn (show (0:ℝ)≤1 by norm_num) (abs_nonneg (n:ℝ)) H)
lemma excited_gap {s:ℝ}(S:0<s)(U:s<1):0<criticalRobin s-euclidRobin s 0 1:=by
  have T:= (mode_euclid_strict S U 0) (show (0:ℝ)∈Ici (0:ℝ) from (le_refl (0:ℝ))) (show (1:ℝ)∈Ici (0:ℝ) from (show (0:ℝ)≤1 by norm_num)) zero_lt_one
  exact sub_pos.mpr (T.trans_eq (euclid_edge _ _))
lemma reference_pos {s ref:ℝ}(S:0<s)(U:s<1)(R:criticalRobin s<ref)(n:ℤ){k:ℝ}(K:0≤k):0<thermalHess s ref n k:=sub_pos.mpr ((mat_bound S U n K).trans_lt R)
lemma hess_index {s δ:ℝ}(S:0<s)(U:s<1)(D:0<δ)(L:δ≤criticalRobin s-euclidRobin s 0 1)(n:ℤ){k:ℝ}(K:0≤k):
    thermalHess s (criticalRobin s-δ) n k<0 ↔ n=0 ∧ k < indexCut s δ:=by
  by_cases Z:n=0
  · subst n;obtain ⟨A,B⟩:=indexCut_spec S U D
    simp only[thermalHess,Int.cast_zero,abs_zero,sub_neg,true_and];rw[←B]
    exact (momentum_strict S U (le_refl 0)).lt_iff_gt A.le K
  · have Q:=mat_excited S U Z K
    exact iff_of_false (by unfold thermalHess;linarith) (fun h=>Z h.1)
lemma modePhase_index {s δ ref:ℝ}(S:0<s)(U:s<1)(D:0<δ)(L:δ≤criticalRobin s-euclidRobin s 0 1)(R:criticalRobin s<ref)(n:ℤ){k:ℝ}(K:0≤k):
    modePhase s (criticalRobin s-δ) ref n k=(if n=0 ∧ k < indexCut s δ then Real.pi else 0):=by
  rw[modePhase,Complex.log_im];have Q:=reference_pos S U R n K
  by_cases H:n=0 ∧ k < indexCut s δ
  · rw[if_pos H];exact Complex.arg_ofReal_of_neg (div_neg_of_neg_of_pos ((hess_index S U D L n K).mpr H) Q)
  · rw[if_neg H];exact Complex.arg_ofReal_of_nonneg (div_nonneg (not_lt.mp (mt (hess_index S U D L n K).mp H)) Q.le)
lemma vol_Ioo {p:ℝ}(P:0≤p):indexVol p=∫k in Ioo (0:ℝ) p,plWeight k:=by rw[indexVol,intervalIntegral.integral_of_le P];exact setIntegral_congr_set Ioo_ae_eq_Ioc.symm
theorem near_index_phase {s δ ref:ℝ}(S:0<s)(U:s<1)(D:0<δ)(L:δ≤criticalRobin s-euclidRobin s 0 1)(R:criticalRobin s<ref):
    phaseTrace s (criticalRobin s-δ) ref=indexVol (indexCut s δ)/4:=by
  let p:=indexCut s δ;have PP:0<p:=(indexCut_spec S U D).1
  have Z(n:ℤ)(N:n≠0):(∫k in Ioi (0:ℝ),plWeight k*modePhase s (criticalRobin s-δ) ref n k)=0:=by
    apply setIntegral_eq_zero_of_forall_eq_zero;intro k K;rw[modePhase_index S U D L R n (show 0<k from K).le,if_neg (fun h=>N h.1),mul_zero]
  have Q:(∫k in Ioi (0:ℝ),plWeight k*modePhase s (criticalRobin s-δ) ref 0 k)=Real.pi*indexVol p:=by
    have E:(∫k in Ioi (0:ℝ),plWeight k*modePhase s (criticalRobin s-δ) ref 0 k)=
        ∫k in Ioi (0:ℝ),(Ioo (0:ℝ) p).indicator (fun x=>Real.pi*plWeight x) k:=by
      apply setIntegral_congr_fun measurableSet_Ioi;intro k K;dsimp only
      rw[modePhase_index S U D L R 0 (show 0<k from K).le]
      by_cases V:k<p
      · rw[if_pos ⟨rfl,V⟩,Set.indicator_of_mem (show k∈Ioo 0 p from ⟨K,V⟩)];ring
      · rw[if_neg (fun h=>V h.2),Set.indicator_of_notMem (show k∉Ioo 0 p from fun h=>V h.2),mul_zero]
    rw[E,setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr Ioo_subset_Ioi_self,integral_const_mul,vol_Ioo PP.le]
  unfold phaseTrace;rw[tsum_eq_single (0:ℤ) Z,Q];field_simp[Real.pi_ne_zero] <;> ring
#print axioms near_index_phase
end
end AdS4CFT3.Scalar.Thermal
