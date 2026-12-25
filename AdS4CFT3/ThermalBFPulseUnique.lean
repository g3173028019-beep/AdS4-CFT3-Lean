import AdS4CFT3.ThermalBFPulseMoment
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Uniqueness of the past source given *one* entire QNM tower, modulo
Lebesgue-null sets. This is mathematical determinacy, not a claim of
stable reconstruction from finitely many noisy observables. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section

lemma bfMoment_test {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0)){k:ℝ}(Z:∀n,bfHistoryMode n k F=0){g:ℝ→ℝ}(G:Continuous g)(K:HasCompactSupport g):
    (∫u in Ici (0:ℝ),g u • bfAgeBase k F u)=0:=by
  let f:=bfAgeBase k F
  have I:IntegrableOn f (Ici 0):=bfAgeBase_int H k
  let m:=∫u in Ici (0:ℝ),‖f u‖
  let z:=∫u in Ici (0:ℝ),g u • f u
  change z=0
  by_contra Q
  have M:0≤m:=integral_nonneg fun _=>norm_nonneg _
  let δ:=‖z‖/(m+1)
  have D:0<δ:=div_pos (norm_pos_iff.mpr Q) (by linarith)
  obtain ⟨p,P⟩:=bfAge_test_approx G K D
  have EV (u:ℝ)(U:0≤u):‖(g u-p.eval (bfAgeCoord u)) • f u‖≤δ*‖f u‖:=by
    rw[norm_smul,Real.norm_eq_abs,abs_sub_comm];exact mul_le_mul_of_nonneg_right (P u U).le (norm_nonneg _)
  let d:=fun u:ℝ=>(g u-p.eval (bfAgeCoord u)) • f u
  have DM:Continuous (fun u:ℝ=>g u-p.eval (bfAgeCoord u)):=G.sub (p.continuous.comp (by unfold bfAgeCoord;fun_prop))
  have DI:IntegrableOn d (Ici 0):=by
    apply (I.norm.const_mul δ).mono' (DM.aestronglyMeasurable.smul I.aestronglyMeasurable)
    filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))] with u U using EV u U
  have J:=bfMoment_poly H Z p
  have E:z=∫u in Ici (0:ℝ),d u:=by
    have A:(fun u:ℝ=>g u • f u)=fun u=>d u+p.eval (bfAgeCoord u) • f u:=by funext u;simp [d,sub_smul]
    unfold z;rw[A,integral_add DI J.1];change _+ (∫u in Ici (0:ℝ),p.eval (bfAgeCoord u) • bfAgeBase k F u)=_;rw[J.2,add_zero]
  have U:‖z‖≤δ*m:=by
    rw[E];unfold m;rw[←integral_const_mul];apply norm_integral_le_of_norm_le (I.norm.const_mul δ)
    filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))] with u U using EV u U
  have S:δ*(m+1)=‖z‖:=div_mul_cancel₀ _ (by linarith)
  nlinarith
theorem bf_qnm_silence {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0)){k:ℝ}(Z:∀n,bfHistoryMode n k F=0):F=ᵐ[volume.restrict (Ici 0)] 0:=by
  have D:=ae_eq_zero_of_integral_contDiff_smul_eq_zero (bfAgeBase_int H k).locallyIntegrable (fun g S K=>bfMoment_test H Z S.continuous K)
  filter_upwards[D] with u U;change Complex.exp (bfRate 0 k*(u:ℂ))*F u=0 at U;exact (mul_eq_zero.mp U).resolve_left (Complex.exp_ne_zero _)
lemma bfHistory_sub {F G:ℝ→ℂ}(HF:IntegrableOn F (Ici 0))(HG:IntegrableOn G (Ici 0))(n:ℕ)(k:ℝ):
    bfHistoryMode n k (fun u=>F u-G u)=bfHistoryMode n k F-bfHistoryMode n k G:=by
  unfold bfHistoryMode;simp_rw[mul_sub];rw[integral_sub (bf_history_pair_int HF n k) (bf_history_pair_int HG n k)]
/-- A single sign of the propagation-frequency pair suffices, at every real
momentum including k=0; this is source reconstruction, not bulk unitarity. -/
theorem single_tower_determines_history {F G:ℝ→ℂ}(HF:IntegrableOn F (Ici 0))(HG:IntegrableOn G (Ici 0))(k:ℝ):
    (∀n,bfHistoryMode n k F=bfHistoryMode n k G) ↔ F=ᵐ[volume.restrict (Ici 0)] G:=by
  constructor
  · intro Z;have S:=bf_qnm_silence (F:=fun u=>F u-G u) (k:=k) (HF.sub HG) (fun n=>by rw[bfHistory_sub HF HG,Z,sub_self])
    filter_upwards[S] with u U;exact sub_eq_zero.mp U
  · intro Z n;apply integral_congr_ae;filter_upwards[Z] with u U;rw[U]
#print axioms single_tower_determines_history
end
end AdS4CFT3.Scalar.Thermal
