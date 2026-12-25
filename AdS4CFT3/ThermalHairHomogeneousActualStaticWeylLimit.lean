import AdS4CFT3.ThermalHairHomogeneousActualStaticGap
import AdS4CFT3.ThermalHairHomogeneousActualRealNormalization
import AdS4CFT3.ThermalHairHomogeneousBFZeroTerminal

/-!
# The actual homogeneous static Weyl endpoint is determined by its true BF source

The selected Jost family extends continuously through the
static centre with actual zero thermal integration charge.
If its static α is nonzero, its true β/α tends to that finite
susceptibility. If α vanishes, β cannot vanish, by true BF
terminal uniqueness. The real static/growing cross-Wronskian
is strictly positive for all sufficiently small n>0. This
fixes the sign of the diverging ratio and proves +∞ left
endpoint without assuming analytic continuation across zero.
The separate static J≠0 sector is not used in this statement.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem real_growth_axis_at_zero:
    Tendsto (fun n:ℝ=>(n:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[closedLaplace] (0:ℂ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with n hn
  exact (show 0<n from hn).le

theorem ActualHomogeneousJostData.actual_static_BF_pair_limit
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M):
    Tendsto (fun n:ℝ=>J.α (n:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (J.α 0))∧
      Tendsto (fun n:ℝ=>J.β (n:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (J.β 0)):=by
  have z0:(0:ℂ)∈closedLaplace:=by change 0≤(0:ℂ).re;norm_num
  exact ⟨((J.BF_continuity B T).1 0 z0).tendsto.comp real_growth_axis_at_zero,
    ((J.BF_continuity B T).2 0 z0).tendsto.comp real_growth_axis_at_zero⟩

theorem ActualHomogeneousJostData.actual_finite_static_Weyl_limit
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (a0:J.α 0≠0):
    Tendsto (fun n:ℝ=>(actualDirichletResponse J.α J.β (n:ℂ)).re)
      (𝓝[>] (0:ℝ)) (𝓝 ((actualDirichletResponse J.α J.β 0).re)):=by
  obtain ⟨A,B'⟩:=J.actual_static_BF_pair_limit B T
  exact Complex.continuous_re.continuousAt.tendsto.comp (B'.div A a0)

theorem ActualHomogeneousJostData.actual_Tendsto_static_inverse_Weyl_zero_right
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (a0:J.α 0=0):
    Tendsto (fun n:ℝ=>(J.α (n:ℂ)).re/(J.β (n:ℂ)).re)
      (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
  have z0:(0:ℂ)∈closedLaplace:=by change 0≤(0:ℂ).re;norm_num
  have bn:J.β 0≠0:=fun e=>J.actual_no_common_BF_source_zero B T z0 ⟨a0,e⟩
  have real: (J.β 0).im=0:=by simpa only [Complex.ofReal_zero] using (J.actual_real_BF_normalization B T (n:=0) le_rfl).2
  have bre:(J.β 0).re≠0:=by
    intro e
    apply bn
    exact Complex.ext e real
  obtain ⟨A,B'⟩:=J.actual_static_BF_pair_limit B T
  have αre:=Complex.continuous_re.continuousAt.tendsto.comp A
  have βre:=Complex.continuous_re.continuousAt.tendsto.comp B'
  have L:Tendsto (fun n:ℝ=>(J.α (n:ℂ)).re/(J.β (n:ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    change Tendsto ((fun n:ℝ=>(J.α (n:ℂ)).re)/(fun n:ℝ=>(J.β (n:ℂ)).re)) _ _
    simpa only [a0,Complex.zero_re,zero_div,Function.comp_def] using αre.div βre bre
  obtain ⟨ε,ep,H⟩:=J.actual_static_cross_BF_positive_small_growth B T
  have q:=βre.const_mul (J.β 0).re
  have p:0<(J.β 0).re*(J.β 0).re:=mul_self_pos.mpr bre
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨L,?_⟩
  filter_upwards [Ioo_mem_nhdsGT ep,q.eventually (Ioi_mem_nhds p)] with n hn hb
  have ha:=H n hn.1 hn.2
  rw [a0,Complex.zero_re,zero_mul,sub_zero] at ha
  change 0<(J.α (n:ℂ)).re/(J.β (n:ℂ)).re
  have eq:(J.α (n:ℂ)).re/(J.β (n:ℂ)).re=
      ((J.β 0).re*(J.α (n:ℂ)).re)/((J.β 0).re*(J.β (n:ℂ)).re):=by
    exact (mul_div_mul_left _ _ bre).symm
  rw [eq]
  exact div_pos ha hb

theorem ActualHomogeneousJostData.actual_divergent_static_Weyl_limit
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (a0:J.α 0=0):
    Tendsto (fun n:ℝ=>(actualDirichletResponse J.α J.β (n:ℂ)).re) (𝓝[>] (0:ℝ)) atTop:=by
  have L:=J.actual_Tendsto_static_inverse_Weyl_zero_right B T a0
  have H:=tendsto_inv_nhdsGT_zero.comp L
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with n np
  obtain ⟨a,b⟩:=J.actual_real_BF_normalization B T (show 0≤n from (show 0<n from np).le)
  have A:((J.α (n:ℂ)).re:ℂ)=J.α (n:ℂ):=Complex.ext rfl (by simpa [a])
  have B':((J.β (n:ℂ)).re:ℂ)=J.β (n:ℂ):=Complex.ext rfl (by simpa [b])
  unfold actualDirichletResponse
  rw [←A,←B',←Complex.ofReal_div,Complex.ofReal_re]
  simp only [Function.comp_apply,inv_div]

#print axioms ActualHomogeneousJostData.actual_finite_static_Weyl_limit
#print axioms ActualHomogeneousJostData.actual_divergent_static_Weyl_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous
