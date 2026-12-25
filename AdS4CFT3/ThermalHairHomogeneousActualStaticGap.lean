import AdS4CFT3.ThermalHairHomogeneousStaticGapComparison
import AdS4CFT3.ThermalHairHomogeneousJostUniformExterior

/-!
# Actual homogeneous growing spectrum has a true gap through the static threshold

For the concrete normalized Jost family, the common actual positive
advanced tip seed, bounded optical clock and uniform exterior
optical field bound are now all constructed. The genuine cross
Wronskian of the constrained selected zero-frequency continuation
and any sufficiently small positive real growth n has strictly
positive BF limit. Hence, if the static selected source vanishes,
the same physical Dirichlet or real Robin source does not vanish
at any sufficiently small n>0. If the static source is nonzero,
closed-frequency continuity excludes small zeros directly.

The proof does not assume static invertibility or ignore a static
Robin threshold. Static thermal integration charge remains
separate; the selected z=0 function is exactly the continuation
of the nonstatic gauge-reduced master.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.actual_static_cross_BF_positive_small_growth
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M):
    ∃ε:ℝ,0<ε∧∀n:ℝ,0<n→n<ε→0<
      (J.β 0).re*(J.α (n:ℂ)).re-(J.α 0).re*(J.β (n:ℂ)).re:=by
  obtain ⟨a,ar,tip⟩:=J.common_positive_static_growing_tip
  obtain ⟨K,Kp,bounded⟩:=J.uniform_exterior_optical_field B T ar
  obtain ⟨Δ,Dp,upper⟩:=actual_optical_clock_positive_increment_cap B J a ar
  have mp:0<P.R/2:=div_pos T.radius (by norm_num)
  obtain ⟨δ,δp,dominates⟩:=actual_cross_Wronskian_small_growth_dominance (t:=τ a) mp Kp Dp
  let ε:=min 1 δ
  have ep:0<ε:=lt_min zero_lt_one δp
  refine ⟨ε,ep,?_⟩
  intro n np ne
  have n1:n≤1:=ne.le.trans (min_le_left _ _)
  have nd:n<δ:=ne.trans_le (min_le_right _ _)
  have z0:(0:ℂ)∈closedLaplace:=by change 0≤(0:ℂ).re;norm_num
  have zn:(n:ℂ)∈closedLaplace:=np.le
  have S:=J.real_rows B T z0
  have H:=J.real_rows B T zn
  obtain ⟨st,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have clock(r:ℝ)(hr:P.R<r):HasDerivAt τ (1/P.s r) r:=by
    simpa only [one_div] using J.background.clock r hr
  have opt:=true_nonextremal_optical_clock_atBot T.gravity T.speed T.speedRatio clock
  have Wtip:=actual_static_cross_Wronskian_tip_zero np (J.physical_rows B T z0).2
    (J.physical_rows B T zn).2 st opt
  have UV:=actual_static_cross_Wronskian_BF_limit B T (J.physical_BF B T z0) (J.physical_BF B T zn)
  apply actual_static_gap_cross_Wronskian ar np mp Kp T.speed clock opt upper S H Wtip
    (tip n np.le n1) _ (dominates n np nd) UV
  intro r hr
  exact ⟨by simpa only [Complex.ofReal_zero] using bounded 0 le_rfl zero_le_one r hr,
    bounded n np.le n1 r hr⟩

theorem real_axis_continuous_nonzero_gap {f:ℂ→ℂ}
    (C:ContinuousOn f closedLaplace) (ne:f 0≠0):
    ∃ε:ℝ,0<ε∧∀n:ℝ,0<n→n<ε→f (n:ℂ)≠0:=by
  have hz:(0:ℂ)∈closedLaplace:=by change 0≤(0:ℂ).re;norm_num
  have T:ContinuousWithinAt f closedLaplace 0:=C 0 hz
  have openNe:IsOpen ({0}ᶜ:Set ℂ):=isClosed_singleton.isOpen_compl
  have e:f 0∈({0}ᶜ:Set ℂ):=ne
  have Q:∀ᶠ z in 𝓝[closedLaplace] (0:ℂ),f z≠0:=
    T.eventually (openNe.mem_nhds e)
  obtain ⟨ε,ep,E⟩:=Metric.mem_nhdsWithin_iff.mp Q
  refine ⟨ε,ep,?_⟩
  intro n np nn
  apply E
  refine ⟨?_,np.le⟩
  simpa [Metric.mem_ball,dist_eq_norm,Complex.norm_real,Real.norm_of_nonneg np.le] using nn

theorem ActualHomogeneousJostData.actual_Dirichlet_positive_growth_gap
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M):
    ∃ε:ℝ,0<ε∧∀n:ℝ,0<n→n<ε→J.α (n:ℂ)≠0:=by
  by_cases zero:J.α 0=0
  · obtain ⟨ε,ep,H⟩:=J.actual_static_cross_BF_positive_small_growth B T
    refine ⟨ε,ep,?_⟩
    intro n np ne nz
    have q:=H n np ne
    rw [static_cross_Wronskian_common_source_zero (β₀:=J.β 0) (β:=J.β (n:ℂ)) (Or.inl ⟨zero,nz⟩)] at q
    exact (lt_irrefl _ q)
  · exact real_axis_continuous_nonzero_gap (J.BF_continuity B T).1 zero

theorem ActualHomogeneousJostData.actual_Robin_positive_growth_gap
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M) (κ:ℝ):
    ∃ε:ℝ,0<ε∧∀n:ℝ,0<n→n<ε→actualRobinSource κ J.α J.β (n:ℂ)≠0:=by
  by_cases zero:actualRobinSource κ J.α J.β 0=0
  · obtain ⟨ε,ep,H⟩:=J.actual_static_cross_BF_positive_small_growth B T
    refine ⟨ε,ep,?_⟩
    intro n np ne nz
    have q:=H n np ne
    have e:J.β 0=(κ:ℂ)*J.α 0:=(sub_eq_zero.mp zero).symm
    have f:J.β (n:ℂ)=(κ:ℂ)*J.α (n:ℂ):=(sub_eq_zero.mp nz).symm
    rw [static_cross_Wronskian_common_source_zero (Or.inr ⟨κ,e,f⟩)] at q
    exact (lt_irrefl _ q)
  · have C:ContinuousOn (actualRobinSource κ J.α J.β) closedLaplace:=
      (continuousOn_const.mul (J.BF_continuity B T).1).sub (J.BF_continuity B T).2
    exact real_axis_continuous_nonzero_gap C zero

#print axioms ActualHomogeneousJostData.actual_static_cross_BF_positive_small_growth
#print axioms ActualHomogeneousJostData.actual_Dirichlet_positive_growth_gap
#print axioms ActualHomogeneousJostData.actual_Robin_positive_growth_gap
end AdS4CFT3.Scalar.Thermal.Homogeneous
