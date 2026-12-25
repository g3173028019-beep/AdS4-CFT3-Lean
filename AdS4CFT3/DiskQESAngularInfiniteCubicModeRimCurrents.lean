import AdS4CFT3.DiskQESAngularInfiniteCubicModeCurrentJets
import AdS4CFT3.DiskQESAngularInfiniteCubicRimSuppression

/-!
# Actual infinite cubic source moments vanish at the conformal rim
The leading actual infinite mixed radial and angular currents
are bounded by t⁴ and t⁵ uniformly in physical azimuth.
The measured cosine and sine moments inherit these same
powers, with the explicit 2π factor. In particular the radial
moment tends to zero, and the angular moment is continuous
up to zero after its actual zero endpoint value is used.
These are source inputs for the actual normalizable
coefficient of each regular positive Fourier mode.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_infinite_cubic_source_moment_rim_bounds {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (q : ℕ) (β : ℝ)
    {t : ℝ} (T : t∈Ioc (0:ℝ) b):
    let h:=infiniteClosedGraph n α j
    let Q:=infiniteRimQuadEnvelope a b M
    let R:=infiniteRimRadialEnvelope a b M
    let A:=infiniteRimAngularEnvelope a M
    |cubicSourceRadialCosMoment h q β t|≤(2*π)*Q*R*t^4 ∧
    |cubicSourceAngularSinMoment h q β t|≤(2*π)*Q*(A/(1-b^2))*t^5 := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  let Q:=infiniteRimQuadEnvelope a b M
  let R:=infiniteRimRadialEnvelope a b M
  let A:=infiniteRimAngularEnvelope a M
  have IR:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*π)
    (f:=fun φ=>physicalCubicRadialCurrent h t φ*cos ((q:ℝ)*φ+β)) (C:=Q*R*t^4) (fun φ _=>by
      rw [Real.norm_eq_abs,abs_mul]
      calc
        _≤|physicalCubicRadialCurrent h t φ| * 1:=mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
        _≤_:=by rw [mul_one];exact (infinite_rim_cubic_current_decay H α T φ).1)
  have IA:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*π)
    (f:=fun φ=>physicalCubicAngularCurrent h t φ*sin ((q:ℝ)*φ+β)) (C:=Q*(A/(1-b^2))*t^5) (fun φ _=>by
      rw [Real.norm_eq_abs,abs_mul]
      calc
        _≤|physicalCubicAngularCurrent h t φ| * 1:=mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)
        _≤_:=by rw [mul_one];exact (infinite_rim_cubic_current_decay H α T φ).2)
  rw [intervalIntegral.integral_of_le (by positivity),sub_zero,abs_of_nonneg (by positivity : 0≤2*π),Real.norm_eq_abs] at IR IA
  exact ⟨IR.trans_eq (by ring),IA.trans_eq (by ring)⟩

theorem actual_infinite_cubic_source_moment_rim_limits {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (q : ℕ) (β : ℝ):
    Tendsto (cubicSourceRadialCosMoment (infiniteClosedGraph n α j) q β) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (cubicSourceAngularSinMoment (infiniteClosedGraph n α j) q β) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let Q:=infiniteRimQuadEnvelope a b M
  let R:=infiniteRimRadialEnvelope a b M
  let A:=infiniteRimAngularEnvelope a M
  have T:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
  have C0:Tendsto (fun t:ℝ=>(2*π)*Q*R*t^4) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using (T.pow 4).const_mul ((2*π)*Q*R)
  have C1:Tendsto (fun t:ℝ=>(2*π)*Q*(A/(1-b^2))*t^5) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using (T.pow 5).const_mul ((2*π)*Q*(A/(1-b^2)))
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ C0
    filter_upwards [Ioo_mem_nhdsGT H.rim_positive] with t T
    rw [Real.norm_eq_abs]
    exact (actual_infinite_cubic_source_moment_rim_bounds H α q β (Ioo_subset_Ioc_self T)).1
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ C1
    filter_upwards [Ioo_mem_nhdsGT H.rim_positive] with t T
    rw [Real.norm_eq_abs]
    exact (actual_infinite_cubic_source_moment_rim_bounds H α q β (Ioo_subset_Ioc_self T)).2

theorem actual_infinite_cubic_angular_source_rim_integrable {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (q : ℕ) (β : ℝ):
    IntegrableOn (cubicSourceAngularSinMoment (infiniteClosedGraph n α j) q β)
      (Ioo (0:ℝ) (1/2)) volume := by
  let F:=cubicSourceAngularSinMoment (infiniteClosedGraph n α j) q β
  have F0:F 0=0:=by
    unfold F cubicSourceAngularSinMoment weakPointwiseSinMoment physicalCubicAngularCurrent cubicWeakMultiplier
    simp
  have L:ContinuousWithinAt F (Ioi (0:ℝ)) 0:=by
    change Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0))
    rw [F0]
    exact (actual_infinite_cubic_source_moment_rim_limits H α q β).2
  have C0:ContinuousOn F (Icc (0:ℝ) (1/2)):=by
    intro t T
    by_cases E:t=0
    · subst t
      have V:ContinuousWithinAt F (Ici (0:ℝ)) 0:=by
        rw [←Ioi_union_left]
        exact L.union continuousWithinAt_singleton
      exact V.mono (fun x X=>X.1)
    · let r:=t/2
      have TT:0<t:=lt_of_le_of_ne T.1 (Ne.symm E)
      have R:0<r:=by dsimp [r];linarith only [TT]
      have RS:r≤3/4:=by dsimp [r];linarith only [T.2]
      have C:=infinite_cubic_angular_sine_moment_continuous_strip H.smooth α q β R RS
        (by norm_num : (3/4:ℝ)<7/8) (by norm_num : (7/8:ℝ)<1)
      have N:Icc r (3/4:ℝ)∈𝓝 t:=Icc_mem_nhds (by dsimp [r];linarith only [TT]) (by linarith only [T.2])
      exact (C.continuousAt N).continuousWithinAt
  exact (C0.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

#print axioms actual_infinite_cubic_source_moment_rim_limits
#print axioms actual_infinite_cubic_angular_source_rim_integrable
end AdS4CFT3.DiskQES.Angular
