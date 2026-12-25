import AdS4CFT3.ThermalHairHomogeneousActualAllSimpleRoots
import AdS4CFT3.ThermalHairHomogeneousActualWeylBand

/-!
# Genuine homogeneous real Dirichlet and Robin source root interlacing

All actual positive Dirichlet roots have nonzero BF numerator.
The true scalar response diverges positively just to the right
and negatively just to the left of each. Between any two
consecutive Dirichlet roots the actual normalized response has
an analytic strictly decreasing branch. For every fixed real
Robin coupling, exactly one true Robin source zero lies in
that interval, and the physical mode space is one-dimensional.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.actual_adjacent_Dirichlet_Robin_interlacing
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {a b:ℝ} (ap:0<a) (ab:a<b) (A:J.α (a:ℂ)=0) (D:J.α (b:ℂ)=0)
    (free:∀r∈Ioo a b,J.α (r:ℂ)≠0) (κ:ℝ):
    ∃!r:ℝ,r∈Ioo a b∧actualRobinSource κ J.α J.β (r:ℂ)=0:=by
  obtain ⟨g,ga,gp,gi,gf,left,_⟩:=J.all_actual_Dirichlet_roots_visible B T ap A
  obtain ⟨h,ha,hp,hi,hf,_,right⟩:=J.all_actual_Dirichlet_roots_visible B T (ap.trans ab) D
  let m:ℝ:=(a+b)/2
  have am:a < m :=by dsimp [m];linarith
  have mb:m < b :=by dsimp [m];linarith
  have nearL:∀ᶠ r in 𝓝[>]a,r∈Ioo a m:=Ioo_mem_nhdsGT am
  have nearR:∀ᶠ r in 𝓝[<]b,r∈Ioo m b:=Ioo_mem_nhdsLT mb
  obtain ⟨x,hx,H⟩:=(nearL.and (left.eventually (eventually_gt_atTop κ))).exists
  obtain ⟨y,hy,L⟩:=(nearR.and (right.eventually (eventually_lt_atBot κ))).exists
  exact J.actual_Weyl_band_Robin_crossing B T ap.le free
    ⟨hx.1,hx.2.trans mb⟩ ⟨am.trans hy.1,hy.2⟩ (hx.2.trans hy.1) H L

#print axioms ActualHomogeneousJostData.actual_adjacent_Dirichlet_Robin_interlacing
end AdS4CFT3.Scalar.Thermal.Homogeneous
