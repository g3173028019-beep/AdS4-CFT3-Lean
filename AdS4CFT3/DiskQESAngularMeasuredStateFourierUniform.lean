import AdS4CFT3.DiskQESAngularStateModeEnergySpectralSummable
import AdS4CFT3.DiskQESAngularStateZeroModeCompleteHeight
import AdS4CFT3.DiskQESAngularActualUniformFourierHeight

/-!
# Actual state response closed Fourier height under ordinary L² forcing
The true positive state modes have summable square-root
energy envelopes, and their actual closed heights are
continuous and bounded by those envelopes; the true
radial zero mode is continuously extended with a regular
axis value. Their real normalized Fourier height series
therefore has full-chart uniform convergence and a true
uniform t sqrt(t) trace. This statement is about height,
not uniform C¹ convergence of an arbitrary L² state
response's classical jets.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def statePairEnvelope (q : ℕ) (v w : ℝ→ℝ) :=
  (sqrt (actualStateModeEnergy q v)+sqrt (actualStateModeEnergy q w))/π

theorem state_pair_envelope_nonneg (q : ℕ) (v w : ℝ→ℝ):
    0≤statePairEnvelope q v w:=by unfold statePairEnvelope;positivity

theorem actual_state_pair_uniform_bound {q : ℕ} {F J f g f' g' v w : ℝ→ℝ}
    (V : ClosedMeasuredStateMode q F f g v) (W : ClosedMeasuredStateMode q J f' g' w)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    |physicalPhasePairGraph q v w t φ|≤statePairEnvelope q v w := by
  unfold physicalPhasePairGraph scalePhysicalGraph sumPhysicalGraph singlePhaseModeGraph statePairEnvelope
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤1/π)]
  have X:=abs_add_le (v t*cos ((q:ℝ)*φ+0)) (w t*cos ((q:ℝ)*φ+(0-π/2)))
  have Y:|v t*cos ((q:ℝ)*φ+0)|≤sqrt (actualStateModeEnergy q v):=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans (by simpa only [mul_one] using V.uniformHeight t T)
  have Z:|w t*cos ((q:ℝ)*φ+(0-π/2))|≤sqrt (actualStateModeEnergy q w):=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans (by simpa only [mul_one] using W.uniformHeight t T)
  exact (mul_le_mul_of_nonneg_left (X.trans (add_le_add Y Z)) (by positivity)).trans_eq (by ring)

theorem actual_state_pair_rim_bound {q : ℕ} {F J f g f' g' v w : ℝ→ℝ}
    (V : ClosedMeasuredStateMode q F f g v) (W : ClosedMeasuredStateMode q J f' g' w)
    {t : ℝ} (T : t∈Icc (0:ℝ) (1/2)) (φ : ℝ):
    |physicalPhasePairGraph q v w t φ|≤(2/3)*statePairEnvelope q v w*t*sqrt t := by
  unfold physicalPhasePairGraph scalePhysicalGraph sumPhysicalGraph singlePhaseModeGraph statePairEnvelope
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤1/π)]
  have X:=abs_add_le (v t*cos ((q:ℝ)*φ+0)) (w t*cos ((q:ℝ)*φ+(0-π/2)))
  have Y:|v t*cos ((q:ℝ)*φ+0)|≤(2/3)*sqrt (actualStateModeEnergy q v)*t*sqrt t:=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans (by simpa only [mul_one] using V.rimHeight t T)
  have Z:|w t*cos ((q:ℝ)*φ+(0-π/2))|≤(2/3)*sqrt (actualStateModeEnergy q w)*t*sqrt t:=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans (by simpa only [mul_one] using W.rimHeight t T)
  exact (mul_le_mul_of_nonneg_left (X.trans (add_le_add Y Z)) (by positivity)).trans_eq (by ring)

theorem actual_state_pair_global_trace_bound {q : ℕ} {F J f g f' g' v w : ℝ→ℝ}
    (V : ClosedMeasuredStateMode q F f g v) (W : ClosedMeasuredStateMode q J f' g' w)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    |physicalPhasePairGraph q v w t φ|≤4*statePairEnvelope q v w*t*sqrt t := by
  let e:=statePairEnvelope q v w
  have E0:0≤e:=state_pair_envelope_nonneg q v w
  by_cases H0:t≤1/2
  · have A:=actual_state_pair_rim_bound V W ⟨T.1,H0⟩ φ
    change |physicalPhasePairGraph q v w t φ|≤4*e*t*sqrt t
    have B:=mul_le_mul_of_nonneg_right (show (2/3:ℝ)*e≤4*e by linarith only [E0]) (mul_nonneg T.1 (sqrt_nonneg t))
    nlinarith only [A,B]
  · have A:=actual_state_pair_uniform_bound V W T φ
    have R: t≤sqrt t:=by
      apply (sq_le_sq₀ T.1 (sqrt_nonneg _)).mp
      rw [sq_sqrt T.1]
      nlinarith only [mul_le_mul_of_nonneg_left T.2 T.1]
    have B:1/4≤t*sqrt t:=by
      have T0:1/2≤t:=le_of_not_ge H0
      nlinarith only [mul_le_mul T0 (T0.trans R) (by norm_num : (0:ℝ)≤1/2) T.1]
    have C0:=mul_le_mul_of_nonneg_left B (mul_nonneg (by norm_num : (0:ℝ)≤4) E0)
    nlinarith only [A,C0]

theorem actual_state_uniform_fourier_trace {F J f g f' g' : ℕ+→ℝ→ℝ} {v w : ℕ+→ℝ→ℝ}
    (V : ∀q:ℕ+,ClosedMeasuredStateMode q.val (F q) (f q) (g q) (v q))
    (W : ∀q:ℕ+,ClosedMeasuredStateMode q.val (J q) (f' q) (g' q) (w q))
    (S : Summable (fun q:ℕ+=>statePairEnvelope q.val (v q) (w q))) {m : ℝ→ℝ}
    (MC : Continuous m) {C : ℝ} (C0 : 0≤C) (B : ∀t∈Icc (0:ℝ) 1,|m t|≤C*t*sqrt t):
    let h:=actualFullUniformFourierHeight (fun t _=>m t/(2*π)) v w
    Measurable h ∧
      TendstoUniformlyOn (fun s:Finset ℕ+=>measuredGraphHeight (actualFinitePhaseReconstruction (fun t _=>m t/(2*π)) s
        (fun q=>q.val) v w)) h atTop infinitePhysicalChart ∧
      ∃D≥0,∀t∈Icc (0:ℝ) 1,∀φ,|h (t,φ)|≤D*t*sqrt t := by
  dsimp only
  classical
  let e:=fun q:ℕ+=>statePairEnvelope q.val (v q) (w q)
  have EN:∀q,0≤e q:=fun q=>state_pair_envelope_nonneg q.val (v q) (w q)
  have ES:0≤∑'q,e q:=tsum_nonneg EN
  have L:TendstoUniformlyOn (fun s:Finset ℕ+=>fun x:ℝ×ℝ=>∑q∈s,physicalPhasePairGraph q.val (v q) (w q) x.1 x.2)
      (actualPositiveFourierHeight v w) atTop infinitePhysicalChart:=
    tendstoUniformlyOn_tsum S (fun q x X=>by rw [Real.norm_eq_abs];exact actual_state_pair_uniform_bound (V q) (W q) X.1 x.2)
  have C1:ContinuousOn (actualPositiveFourierHeight v w) infinitePhysicalChart:=by
    apply L.continuousOn
    apply Frequently.of_forall
    intro s
    apply continuousOn_finsetSum
    intro q Q
    unfold physicalPhasePairGraph scalePhysicalGraph sumPhysicalGraph singlePhaseModeGraph
    have V0:Continuous (fun x:ℝ×ℝ=>v q x.1):=(V q).continuous.comp continuous_fst
    have W0:Continuous (fun x:ℝ×ℝ=>w q x.1):=(W q).continuous.comp continuous_fst
    have A:Continuous (fun x:ℝ×ℝ=>cos ((q.val:ℝ)*x.2+0)):=by fun_prop
    have B:Continuous (fun x:ℝ×ℝ=>cos ((q.val:ℝ)*x.2+(0-π/2))):=by fun_prop
    exact (continuous_const.mul ((V0.mul A).add (W0.mul B))).continuousOn
  have C2:Continuous (fun x:ℝ×ℝ=>m x.1/(2*π)):=(MC.comp continuous_fst).div_const _
  refine ⟨C2.measurable.add (C1.measurable_piecewise continuous_zero.continuousOn (measurableSet_Icc.prod MeasurableSet.univ)),?_,?_⟩
  · rw [Metric.tendstoUniformlyOn_iff] at L ⊢
    intro ε E
    filter_upwards [L ε E] with s Q x X
    unfold actualFullUniformFourierHeight measuredGraphHeight actualFinitePhaseReconstruction
    simp only [Set.piecewise,if_pos X]
    rw [dist_eq_norm,add_sub_add_left_eq_sub]
    simpa only [dist_eq_norm] using Q x X
  · refine ⟨C/(2*π)+4*(∑'q,e q),by positivity,?_⟩
    intro t T φ
    have X:(t,φ)∈infinitePhysicalChart:=⟨T,mem_univ _⟩
    have B0:∀q:ℕ+,|physicalPhasePairGraph q.val (v q) (w q) t φ|≤4*e q*t*sqrt t:=
      fun q=>actual_state_pair_global_trace_bound (V q) (W q) T φ
    have A:Summable (fun q:ℕ+=>‖physicalPhasePairGraph q.val (v q) (w q) t φ‖):=
      Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun q=>by rw [Real.norm_eq_abs];exact B0 q)
        (((S.mul_left 4).mul_right t).mul_right (sqrt t))
    have M:|actualPositiveFourierHeight v w (t,φ)|≤4*(∑'q,e q)*t*sqrt t:=by
      rw [←Real.norm_eq_abs]
      unfold actualPositiveFourierHeight
      apply (norm_tsum_le_tsum_norm A).trans
      have K:=A.tsum_le_tsum (fun q=>by rw [Real.norm_eq_abs];exact B0 q) (((S.mul_left 4).mul_right t).mul_right (sqrt t))
      rw [tsum_mul_right,tsum_mul_right,tsum_mul_left] at K
      exact K
    have D0:|m t/(2*π)|≤(C/(2*π))*t*sqrt t:=by
      rw [abs_div,abs_of_pos two_pi_pos]
      exact (div_le_div_of_nonneg_right (B t T) two_pi_pos.le).trans_eq (by ring)
    unfold actualFullUniformFourierHeight
    simp only [Set.piecewise,if_pos X]
    have K:=abs_add_le (m t/(2*π)) (actualPositiveFourierHeight v w (t,φ))
    change |m t/(2*π)+actualPositiveFourierHeight v w (t,φ)|≤_
    nlinarith only [D0,M,K]

#print axioms actual_state_uniform_fourier_trace
end AdS4CFT3.DiskQES.Angular
