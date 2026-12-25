import AdS4CFT3.ThermalHairHomogeneousActualInterlacing
import AdS4CFT3.ThermalHairHomogeneousActualStaticWeylLimit

/-! The exact first real Robin band threshold from the genuine constrained static source coefficients. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.actual_first_band_crossing_of_endpoint_values
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {b κ:ℝ} (bp:0<b) (root:J.α (b:ℂ)=0) (free:∀r∈Ioo 0 b,J.α (r:ℂ)≠0)
    (left:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),κ<(actualDirichletResponse J.α J.β (r:ℂ)).re):
    ∃!r:ℝ,r∈Ioo 0 b∧actualRobinSource κ J.α J.β (r:ℂ)=0:=by
  obtain ⟨g,ga,gp,gi,gf,_,right⟩:=J.all_actual_Dirichlet_roots_visible B T bp root
  let m:=b/2
  have m0:0 < m :=by dsimp [m];linarith
  have mb:m < b :=by dsimp [m];linarith
  have nearL:∀ᶠ r in 𝓝[>](0:ℝ),r∈Ioo 0 m:=Ioo_mem_nhdsGT m0
  have nearR:∀ᶠ r in 𝓝[<]b,r∈Ioo m b:=Ioo_mem_nhdsLT mb
  obtain ⟨x,hx,H⟩:=(nearL.and left).exists
  obtain ⟨y,hy,L⟩:=(nearR.and (right.eventually (eventually_lt_atBot κ))).exists
  exact J.actual_Weyl_band_Robin_crossing B T le_rfl free
    ⟨hx.1,hx.2.trans mb⟩ ⟨m0.trans hy.1,hy.2⟩ (hx.2.trans hy.1) H L

theorem ActualHomogeneousJostData.actual_first_band_finite_static_threshold
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {b κ:ℝ} (bp:0<b) (root:J.α (b:ℂ)=0) (free:∀r∈Ioo 0 b,J.α (r:ℂ)≠0)
    (a0:J.α 0≠0):
    (∃!r:ℝ,r∈Ioo 0 b∧actualRobinSource κ J.α J.β (r:ℂ)=0)↔
      κ<(actualDirichletResponse J.α J.β 0).re:=by
  have L:=J.actual_finite_static_Weyl_limit B T a0
  constructor
  · rintro ⟨r,⟨hr,R⟩,_⟩
    have M:=J.actual_Weyl_band_strict_antitone B T (a:=0) le_rfl free
    have eq:=(J.actual_Robin_source_iff_Weyl B T hr.1 (free r hr)).mp R
    let x:=r/2
    have xp:0<x:=by dsimp [x];linarith [hr.1]
    have xr:x<r:=by dsimp [x];linarith [hr.1]
    have xb:=xr.trans hr.2
    have cmp:(actualDirichletResponse J.α J.β (x:ℂ)).re≤(actualDirichletResponse J.α J.β 0).re:=by
      apply ge_of_tendsto L
      filter_upwards [Ioo_mem_nhdsGT xp] with t ht
      exact (M ⟨ht.1,ht.2.trans xb⟩ ⟨xp,xb⟩ ht.2).le
    rw [←eq]
    exact (M ⟨xp,xb⟩ hr xr).trans_le cmp
  · intro h
    exact J.actual_first_band_crossing_of_endpoint_values B T bp root free (L.eventually (Ioi_mem_nhds h))

theorem ActualHomogeneousJostData.actual_first_band_divergent_static_Robin_unique
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {b:ℝ} (bp:0<b) (root:J.α (b:ℂ)=0) (free:∀r∈Ioo 0 b,J.α (r:ℂ)≠0)
    (a0:J.α 0=0) (κ:ℝ):
    ∃!r:ℝ,r∈Ioo 0 b∧actualRobinSource κ J.α J.β (r:ℂ)=0:=
  J.actual_first_band_crossing_of_endpoint_values B T bp root free
    ((J.actual_divergent_static_Weyl_limit B T a0).eventually (eventually_gt_atTop κ))

#print axioms ActualHomogeneousJostData.actual_first_band_finite_static_threshold
#print axioms ActualHomogeneousJostData.actual_first_band_divergent_static_Robin_unique
end AdS4CFT3.Scalar.Thermal.Homogeneous
