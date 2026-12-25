import AdS4CFT3.DiskQESAngularActualPhasePairUniformHeight
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Actual closed-chart uniform Fourier height and energy Hardy trace
One true angular energy derivative makes the physical
positive pair height envelopes summable. The actual
classical positive pair series converges uniformly on
the full closed physical chart; its height is continuous
there and measurable when extended off the chart. Adding
the actual radial mean gives a uniform t sqrt(t) bound
up to both endpoints. Uniform height convergence is not
the same as uniform convergence of derivatives.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualPositiveFourierHeight (v w : ℕ+→ℝ→ℝ) (x : ℝ×ℝ) :=
  ∑'q:ℕ+,physicalPhasePairGraph q.val (v q) (w q) x.1 x.2

def actualFullUniformFourierHeight (g : ℝ→ℝ→ℝ) (v w : ℕ+→ℝ→ℝ) (x : ℝ×ℝ) := by
  classical
  exact measuredGraphHeight g x+infinitePhysicalChart.piecewise (actualPositiveFourierHeight v w) 0 x

theorem actual_positive_fourier_height_continuous {F J : ℕ+→ℝ→ℝ} {v w : ℕ+→ℝ→ℝ}
    (G : ∀q:ℕ+,MixedPhysicalModeResponse q.val (F q) (v q))
    (K : ∀q:ℕ+,MixedPhysicalModeResponse q.val (J q) (w q))
    (S : Summable (fun q:ℕ+=>actualPhasePairHeightEnvelope q.val (v q) (w q))):
    ContinuousOn (actualPositiveFourierHeight v w) infinitePhysicalChart := by
  unfold actualPositiveFourierHeight
  refine continuousOn_tsum (fun q=>?_) S (fun q x X=>?_)
  · unfold physicalPhasePairGraph scalePhysicalGraph sumPhysicalGraph singlePhaseModeGraph
    have V:ContinuousOn (fun x:ℝ×ℝ=>v q x.1) infinitePhysicalChart:=
      (G q).heightCont.comp continuous_fst.continuousOn (fun x X=>X.1)
    have W:ContinuousOn (fun x:ℝ×ℝ=>w q x.1) infinitePhysicalChart:=
      (K q).heightCont.comp continuous_fst.continuousOn (fun x X=>X.1)
    have C:Continuous (fun x:ℝ×ℝ=>cos ((q.val:ℝ)*x.2+0)):=by fun_prop
    have D:Continuous (fun x:ℝ×ℝ=>cos ((q.val:ℝ)*x.2+(0-π/2))) :=by fun_prop
    exact continuousOn_const.mul ((V.mul C.continuousOn).add (W.mul D.continuousOn))
  · rw [Real.norm_eq_abs]
    exact actual_phase_pair_uniform_height q.pos (G q) (K q) X.1 x.2

theorem actual_full_uniform_fourier_height_measurable {g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph g)
    {F J : ℕ+→ℝ→ℝ} {v w : ℕ+→ℝ→ℝ}
    (G : ∀q:ℕ+,MixedPhysicalModeResponse q.val (F q) (v q))
    (K : ∀q:ℕ+,MixedPhysicalModeResponse q.val (J q) (w q))
    (S : Summable (fun q:ℕ+=>actualPhasePairHeightEnvelope q.val (v q) (w q))):
    Measurable (actualFullUniformFourierHeight g v w) := by
  classical
  unfold actualFullUniformFourierHeight
  exact H.measuredHeight.add ((actual_positive_fourier_height_continuous G K S).measurable_piecewise
    continuous_zero.continuousOn (measurableSet_Icc.prod MeasurableSet.univ))

theorem actual_full_fourier_height_uniform_limit {g : ℝ→ℝ→ℝ} {F J : ℕ+→ℝ→ℝ} {v w : ℕ+→ℝ→ℝ}
    (G : ∀q:ℕ+,MixedPhysicalModeResponse q.val (F q) (v q))
    (K : ∀q:ℕ+,MixedPhysicalModeResponse q.val (J q) (w q))
    (S : Summable (fun q:ℕ+=>actualPhasePairHeightEnvelope q.val (v q) (w q))):
    TendstoUniformlyOn (fun s:Finset ℕ+=>measuredGraphHeight (actualFinitePhaseReconstruction g s (fun q=>q.val) v w))
      (actualFullUniformFourierHeight g v w) atTop infinitePhysicalChart := by
  have L:TendstoUniformlyOn (fun s:Finset ℕ+=>fun x:ℝ×ℝ=>∑q∈s,physicalPhasePairGraph q.val (v q) (w q) x.1 x.2)
      (actualPositiveFourierHeight v w) atTop infinitePhysicalChart:=
    tendstoUniformlyOn_tsum S (fun q x X=>by rw [Real.norm_eq_abs];exact actual_phase_pair_uniform_height q.pos (G q) (K q) X.1 x.2)
  rw [Metric.tendstoUniformlyOn_iff] at L ⊢
  intro ε E
  filter_upwards [L ε E] with s Q x X
  unfold actualFullUniformFourierHeight measuredGraphHeight actualFinitePhaseReconstruction
  simp only [Set.piecewise,if_pos X]
  rw [dist_eq_norm,add_sub_add_left_eq_sub]
  simpa only [dist_eq_norm] using Q x X

theorem actual_full_fourier_height_three_halves {g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph g) {F J : ℕ+→ℝ→ℝ}
    {v w : ℕ+→ℝ→ℝ} (G : ∀q:ℕ+,MixedPhysicalModeResponse q.val (F q) (v q))
    (K : ∀q:ℕ+,MixedPhysicalModeResponse q.val (J q) (w q))
    (S : Summable (fun q:ℕ+=>actualPhasePairHeightEnvelope q.val (v q) (w q))):
    ∃D≥0,∀t∈Icc (0:ℝ) 1,∀φ,|actualFullUniformFourierHeight g v w (t,φ)|≤D*t*sqrt t := by
  let e:=fun q:ℕ+=>actualPhasePairHeightEnvelope q.val (v q) (w q)
  have EN:∀q,0≤e q:=fun q=>actual_phase_pair_height_envelope_nonneg q.val (v q) (w q)
  have ES:0≤∑'q,e q:=tsum_nonneg EN
  obtain ⟨C,C0,V⟩:=H.uvCubic
  refine ⟨C+4*(∑'q,e q),by positivity,?_⟩
  intro t T φ
  have X:(t,φ)∈infinitePhysicalChart:=⟨T,mem_univ _⟩
  have K0:∀q:ℕ+,|physicalPhasePairGraph q.val (v q) (w q) t φ|≤4*e q*t*sqrt t:=by
    intro q
    by_cases H0:t≤1/2
    · have A:=actual_phase_pair_rim_height q.pos (G q) (K q) T.1 H0 φ
      have B:=mul_le_mul_of_nonneg_right (show (2/3:ℝ)*e q≤4*e q by linarith only [EN q])
        (mul_nonneg T.1 (sqrt_nonneg t))
      nlinarith only [A,B]
    · have A:=actual_phase_pair_uniform_height q.pos (G q) (K q) T φ
      have R: t≤sqrt t:=by
        apply (sq_le_sq₀ T.1 (sqrt_nonneg _)).mp
        rw [sq_sqrt T.1]
        nlinarith only [mul_le_mul_of_nonneg_left T.2 T.1]
      have B:1/4≤t*sqrt t:=by
        have T0:1/2≤t:=le_of_not_ge H0
        nlinarith only [mul_le_mul T0 (T0.trans R) (by norm_num : (0:ℝ)≤1/2) T.1]
      have C0:=mul_le_mul_of_nonneg_left B (mul_nonneg (by norm_num : (0:ℝ)≤4) (EN q))
      nlinarith only [A,C0]
  have P:Summable (fun q:ℕ+=>‖physicalPhasePairGraph q.val (v q) (w q) t φ‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun q=>by rw [Real.norm_eq_abs];exact K0 q)
      (((S.mul_left 4).mul_right t).mul_right (sqrt t))
  have M:|actualPositiveFourierHeight v w (t,φ)|≤4*(∑'q,e q)*t*sqrt t:=by
    rw [←Real.norm_eq_abs]
    unfold actualPositiveFourierHeight
    apply (norm_tsum_le_tsum_norm P).trans
    have A:=P.tsum_le_tsum (fun q=>by rw [Real.norm_eq_abs];exact K0 q) (((S.mul_left 4).mul_right t).mul_right (sqrt t))
    rw [tsum_mul_right,tsum_mul_right,tsum_mul_left] at A
    exact A
  have R:t≤sqrt t:=by
    apply (sq_le_sq₀ T.1 (sqrt_nonneg _)).mp
    rw [sq_sqrt T.1]
    nlinarith only [mul_le_mul_of_nonneg_left T.2 T.1]
  have N:|g t φ|≤C*t*sqrt t:=by
    apply (V t T φ).trans
    have B:(t:ℝ)^2≤sqrt t:= (by nlinarith only [mul_le_mul_of_nonneg_left T.2 T.1] : t^2≤t).trans R
    nlinarith only [mul_le_mul_of_nonneg_left B (mul_nonneg C0 T.1)]
  unfold actualFullUniformFourierHeight
  simp only [Set.piecewise,if_pos X]
  have B:=abs_add_le (g t φ) (actualPositiveFourierHeight v w (t,φ))
  change |g t φ+actualPositiveFourierHeight v w (t,φ)|≤_
  nlinarith only [B,N,M]

#print axioms actual_full_fourier_height_uniform_limit
#print axioms actual_full_fourier_height_three_halves
end AdS4CFT3.DiskQES.Angular
