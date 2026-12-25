import AdS4CFT3.ThermalHairHomogeneousActualOuterRobinBands
import AdS4CFT3.ThermalHairHomogeneousCompletePhysicalSourceSpectrum

/-!
# Exact homogeneous Robin stability classification on a Dirichlet-free background

Suppose the actual positive growth Dirichlet spectrum is empty.
The genuine scalar susceptibility is strictly decreasing for
n>0 and tends to -∞ at large n. Its true selected static BF
endpoint is either finite χ₀ or divergent +∞. In the finite
case a fixed real Robin source has one growing mode iff
κ<χ₀, and otherwise none; in the divergent case every finite
κ gives one growing root. All nonreal growing modes and all
nonzero real-frequency undriven modes are excluded by the
actual original flux. This is a conditional stability theorem,
not an assertion every finite-hair background is Dirichlet free.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.actual_dirichlet_free_Robin_growth_threshold
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (free:∀r:ℝ,0<r→J.α (r:ℂ)≠0) (a0:J.α 0≠0) (κ:ℝ):
    (∃!r:ℝ,0<r∧actualRobinSource κ J.α J.β (r:ℂ)=0)↔
       κ<(actualDirichletResponse J.α J.β 0).re:=by
  have M:=J.actual_unbounded_Weyl_band_strict_antitone B T (a:=0) le_rfl free
  have L:=J.actual_finite_static_Weyl_limit B T a0
  constructor
  · rintro ⟨r,⟨rp,R⟩,_⟩
    have qr:=(J.actual_Robin_source_iff_Weyl B T rp (free r rp)).mp R
    let x:=r/2
    have xp:0<x:=by dsimp [x];linarith
    have xr:x<r:=by dsimp [x];linarith
    have cmp:(actualDirichletResponse J.α J.β (x:ℂ)).re≤(actualDirichletResponse J.α J.β 0).re:=by
      apply ge_of_tendsto L
      filter_upwards [Ioo_mem_nhdsGT xp] with t ht
      exact (M ht.1 xp ht.2).le
    rw [←qr]
    exact (M xp rp xr).trans_le cmp
  · intro high
    obtain ⟨x,xp,H⟩:=((show ∀ᶠ x:ℝ in 𝓝[>](0:ℝ),0<x from self_mem_nhdsWithin).and
      (L.eventually (Ioi_mem_nhds high))).exists
    exact J.actual_unbounded_Robin_crossing B T le_rfl free xp H

theorem ActualHomogeneousJostData.actual_dirichlet_free_Robin_divergent_static_unique
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (free:∀r:ℝ,0<r→J.α (r:ℂ)≠0) (a0:J.α 0=0) (κ:ℝ):
    ∃!r:ℝ,0<r∧actualRobinSource κ J.α J.β (r:ℂ)=0:=by
  have L:=J.actual_divergent_static_Weyl_limit B T a0
  obtain ⟨x,xp,H⟩:=((show ∀ᶠ x:ℝ in 𝓝[>](0:ℝ),0<x from self_mem_nhdsWithin).and
    (L.eventually (eventually_gt_atTop κ))).exists
  exact J.actual_unbounded_Robin_crossing B T le_rfl free xp H

theorem ActualHomogeneousJostData.actual_dirichlet_free_physical_Robin_no_growth
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (free:∀r:ℝ,0<r→J.α (r:ℂ)≠0) (a0:J.α 0≠0) {κ:ℝ}
    (stable:(actualDirichletResponse J.α J.β 0).re≤κ):
    ∀z∈openLaplace,¬actualRegularHomogeneousRobinMode P τ κ z:=by
  intro z zp physical
  have re:0<z.re:=zp
  have hz:z∈closedLaplace:=re.le
  have root:actualRobinSource κ J.α J.β z=0:=(J.actual_regular_Robin_mode_iff B T hz κ).mp physical
  have im:z.im=0:=by
    by_contra ne
    exact (((J.response B T).no_nonreal_growth z hz ne).2 κ) root
  have eq:z=(z.re:ℂ):=Complex.ext rfl (by simp [im])
  have rr:actualRobinSource κ J.α J.β (z.re:ℂ)=0:=eq ▸ root
  have slope:=(J.actual_Robin_source_iff_Weyl B T re (free z.re re)).mp rr
  let x:=z.re/2
  have xp:0<x:=by dsimp [x];linarith
  have xr:x<z.re:=by dsimp [x];linarith
  have M:=J.actual_unbounded_Weyl_band_strict_antitone B T (a:=0) le_rfl free
  have L:=J.actual_finite_static_Weyl_limit B T a0
  have cmp:(actualDirichletResponse J.α J.β (x:ℂ)).re≤(actualDirichletResponse J.α J.β 0).re:=by
    apply ge_of_tendsto L
    filter_upwards [Ioo_mem_nhdsGT xp] with t ht
    exact (M ht.1 xp ht.2).le
  have impossible:=((M xp re xr).trans_le cmp).trans_le stable
  exact impossible.not_ge (le_of_eq slope.symm)

#print axioms ActualHomogeneousJostData.actual_dirichlet_free_Robin_growth_threshold
#print axioms ActualHomogeneousJostData.actual_dirichlet_free_physical_Robin_no_growth
end AdS4CFT3.Scalar.Thermal.Homogeneous
