import AdS4CFT3.ThermalHairHomogeneousActualInterlacing
import AdS4CFT3.ThermalHairHomogeneousActualWeylHighLimit
import AdS4CFT3.ThermalHairHomogeneousActualFirstRobinBand

/-!
# Genuine outer real homogeneous Robin spectral bands

The last pole-free Dirichlet interval extends to +∞ in the
Laplace growth variable: the true high-frequency susceptibility
tends to -∞, whereas the right side of its last Dirichlet pole
is +∞. Hence it contains exactly one fixed-real-Robin root.
For the first band, the actual constrained static α/β pair
determines the left endpoint: either finite χ₀ or +∞. The
threshold is strict κ<χ₀ if finite and every real κ if
divergent. All statements are exact physical source roots,
not assumed properties of an abstract scalar transfer function.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.actual_unbounded_Weyl_band_strict_antitone
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {a:ℝ} (ap:0≤a) (free:∀r>a,J.α (r:ℂ)≠0):
    StrictAntiOn (fun r:ℝ=>(actualDirichletResponse J.α J.β (r:ℂ)).re) (Ioi a):=by
  intro x hx y hy xy
  let b:=y+1
  exact J.actual_Weyl_band_strict_antitone B T (b:=b) ap (fun r hr=>free r hr.1)
    ⟨hx,xy.trans (lt_add_one y)⟩ ⟨hy,lt_add_one y⟩ xy

theorem ActualHomogeneousJostData.actual_unbounded_Robin_crossing
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {a κ x:ℝ} (ap:0≤a) (free:∀r>a,J.α (r:ℂ)≠0) (xa:a<x)
    (high:κ<(actualDirichletResponse J.α J.β (x:ℂ)).re):
    ∃!r:ℝ,a<r∧actualRobinSource κ J.α J.β (r:ℂ)=0:=by
  have limit:=(J.actual_Weyl_high_limit B T).2
  obtain ⟨y,xy,low⟩:=((eventually_gt_atTop x).and (limit.eventually (eventually_lt_atBot κ))).exists
  let b:=y+1
  have yp:a<y:=xa.trans xy
  obtain ⟨r,hr,_⟩:=J.actual_Weyl_band_Robin_crossing B T (b:=b) ap
    (fun r hr=>free r hr.1) ⟨xa,xy.trans (lt_add_one y)⟩ ⟨yp,lt_add_one y⟩ xy high low
  refine ⟨r,⟨hr.1.1,hr.2⟩,?_⟩
  intro t ht
  have M:=J.actual_unbounded_Weyl_band_strict_antitone B T ap free
  apply M.injOn ht.1 hr.1.1
  exact ((J.actual_Robin_source_iff_Weyl B T (ap.trans_lt ht.1) (free t ht.1)).mp ht.2).trans
    ((J.actual_Robin_source_iff_Weyl B T (ap.trans_lt hr.1.1) (free r hr.1.1)).mp hr.2).symm

theorem ActualHomogeneousJostData.actual_final_Dirichlet_band_Robin_unique
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {a:ℝ} (ap:0<a) (root:J.α (a:ℂ)=0) (free:∀r>a,J.α (r:ℂ)≠0) (κ:ℝ):
    ∃!r:ℝ,a<r∧actualRobinSource κ J.α J.β (r:ℂ)=0:=by
  obtain ⟨g,ga,gp,gi,gf,left,_⟩:=J.all_actual_Dirichlet_roots_visible B T ap root
  obtain ⟨x,xa,high⟩:=((show ∀ᶠ x in 𝓝[>]a,a<x from self_mem_nhdsWithin).and
    (left.eventually (eventually_gt_atTop κ))).exists
  exact J.actual_unbounded_Robin_crossing B T ap.le free xa high

#print axioms ActualHomogeneousJostData.actual_final_Dirichlet_band_Robin_unique
end AdS4CFT3.Scalar.Thermal.Homogeneous
