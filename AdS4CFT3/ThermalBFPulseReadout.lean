import AdS4CFT3.ThermalBFPulseProjection
import AdS4CFT3.ThermalBFPulseUnique

/-! Injectivity from the *actual arbitrarily late output*, with no QNM
amplitudes supplied. A nonzero integrable source cannot produce a record
smaller than every overtone asymptotically. No complex analytic continuation
from an observed frequency band is a hypothesis. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section

def bfSuperquiet (k:ℝ)(F:ℝ→ℂ):Prop:=∀n:ℕ,Tendsto (fun t:ℝ=>(bfPoleScale n t:ℂ)*bfAfter k F t) atTop (𝓝 0)
lemma bf_silent_amplitudes {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0)){k:ℝ}(Q:bfSuperquiet k F)(n:ℕ):
    bfHistoryMode n k F=0 ∧ bfHistoryMode n (-k) F=0:=by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have S(t:ℝ):∑j∈Finset.range n,bfDrivenMode j k F t=0:=by
      apply Finset.sum_eq_zero;intro j J;obtain ⟨a,b⟩:=ih j (Finset.mem_range.mp J);simp [bfDrivenMode,a,b]
    have L:Tendsto (bfResidual n k F) atTop (𝓝 0):=by
      apply (Q n).congr';exact Eventually.of_forall fun t=>by simp [bfResidual,S t]
    have B:Tendsto (bfOvertone n k F) atTop (𝓝 0):=by
      simpa [Pi.sub_def] using L.sub (overtone_projection H n k)
    by_cases K:k=0
    · subst k
      have B':Tendsto (fun _:ℝ=>2*bfHistoryMode n 0 F) atTop (𝓝 0):=by
        apply B.congr';exact Eventually.of_forall fun t=>by simp [bfOvertone,bfTravellingPair,bfUnit,two_mul]
      have p:2*bfHistoryMode n 0 F=0:=tendsto_nhds_unique tendsto_const_nhds B'
      have a:bfHistoryMode n 0 F=0:=(mul_eq_zero.mp p).resolve_left two_ne_zero
      simpa using And.intro a a
    · exact bfPair_nonvanishing K B
lemma bfAfter_congr {F G:ℝ→ℂ}(Z:F=ᵐ[volume.restrict (Ici 0)] G)(k t:ℝ):bfAfter k F t=bfAfter k G t:=by
  apply integral_congr_ae;filter_upwards[Z] with u U;rw[U]
theorem no_superquiet_nonzero_pulse {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0))(k:ℝ):
    bfSuperquiet k F ↔ F=ᵐ[volume.restrict (Ici 0)] 0:=by
  constructor
  · intro Q;exact bf_qnm_silence H (fun n=>(bf_silent_amplitudes H Q n).1)
  · intro E n;apply (tendsto_const_nhds (x:=(0:ℂ))).congr';exact Eventually.of_forall fun t=>by change 0=(bfPoleScale n t:ℂ)*bfAfter k F t;rw[bfAfter_congr E];simp [bfAfter]
lemma bfAfter_sub {F G:ℝ→ℂ}(H:IntegrableOn F (Ici 0))(J:IntegrableOn G (Ici 0))(k:ℝ){t:ℝ}(T:0<t):
    bfAfter k (fun u=>F u-G u) t=bfAfter k F t-bfAfter k G t:=by
  unfold bfAfter;simp_rw[mul_sub];exact integral_sub (bfAfter_int H k T) (bfAfter_int J k T)
/-- Eventual equality of one complex output time trace is equivalent to
equality of all past sources, a.e. Time need not be observed near switch-off. -/
theorem late_trace_determines_history {F G:ℝ→ℂ}(H:IntegrableOn F (Ici 0))(J:IntegrableOn G (Ici 0))(k:ℝ):
    (bfAfter k F=ᶠ[atTop] bfAfter k G) ↔ F=ᵐ[volume.restrict (Ici 0)] G:=by
  constructor
  · intro L
    have Q:bfSuperquiet k (fun u=>F u-G u):=by
      intro n;apply (tendsto_const_nhds (x:=(0:ℂ))).congr'
      filter_upwards[L,eventually_gt_atTop (0:ℝ)] with t V T;rw[bfAfter_sub H J k T,V,sub_self,mul_zero]
    have E:=(no_superquiet_nonzero_pulse (F:=fun u=>F u-G u) (H.sub J) k).mp Q
    filter_upwards[E] with u U;exact sub_eq_zero.mp U
  · intro E;exact Eventually.of_forall (bfAfter_congr E k)
#print axioms no_superquiet_nonzero_pulse
#print axioms late_trace_determines_history
end
end AdS4CFT3.Scalar.Thermal
