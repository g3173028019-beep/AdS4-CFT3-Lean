import AdS4CFT3.ThermalHairPolarGlobalMeromorphicStress
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A pole-free growth-side collar of every compact nonzero frequency band

The interior isolated-zero theorem does not by itself exclude zeros
accumulating at a nonzero boundary frequency. Match the globally
defined physical columns on the growth side to the genuine analytic
incoming columns across each such center. Optical positivity and
compactness give a single strictly positive width on a compact band.
No uniform width as ω→0, |ω|→∞ or κ varies is claimed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

theorem no_pinch_at_real_frequency (F : GeometricRates d s Z φ p) (gp : 0<γ) (lp : 0<lam) (mp : 0<μ)
    (κ : ℝ) {z₀ : ℂ} (iz : z₀.re=0) (nz : z₀≠0) :
    let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
    ∀ᶠ z in 𝓝 z₀,0≤z.re → (fixedMatrix U V).det z≠0 ∧ (mixedMatrix U V κ μ).det z≠0 :=by
  have nonneg:0≤z₀.re:=iz.ge
  obtain ⟨U,u,cu⟩:=H.local_canonical_readings F gp.le lp nonneg nz 1 0
  obtain ⟨V,v,cv⟩:=H.local_canonical_readings F gp.le lp nonneg nz 0 1
  have E:=H.readings_plane mp nz cu.self_of_nhds cv.self_of_nhds
  have G:=H.optical_background F mp
  have fd:(fixedMatrix U V).IsAnalyticAt z₀:=⟨u.m,v.m,u.alpha,v.alpha⟩
  have fx:(mixedMatrix U V κ μ).IsAnalyticAt z₀:=⟨u.m,v.m,(BoundaryChannels.all_stress_analytic u γ lam 0 0 κ μ).2.2,
    (BoundaryChannels.all_stress_analytic v γ lam 0 0 κ μ).2.2⟩
  have D:(fixedMatrix U V).det z₀≠0:=E.Dirichlet_det G gp lp iz nz
  have X:(mixedMatrix U V κ μ).det z₀≠0:=E.all_real_Robin_det G gp lp iz nz κ
  filter_upwards [cu,cv,(SpectralMatrix.det_analytic fd).continuousAt.eventually_ne D,
    (SpectralMatrix.det_analytic fx).continuousAt.eventually_ne X] with z p q d₁ d₂
  intro zp
  have a:H.globalReadings lam 1 0 z=U.readings z:=H.unique_boundary_readings lp zp (H.own_readings ⟨_,p⟩) p
  have b:H.globalReadings lam 0 1 z=V.readings z:=H.unique_boundary_readings lp zp (H.own_readings ⟨_,q⟩) q
  constructor <;> dsimp only [normalizedChannel,fromReadings,fixedMatrix,mixedMatrix,SpectralMatrix.det,BoundaryChannels.source,BoundaryChannels.betaAt] <;>
    rw [a,b] <;> assumption

theorem uniform_compact_band_collar (F : GeometricRates d s Z φ p) (gp : 0<γ) (lp : 0<lam) (mp : 0<μ)
    (κ : ℝ) {K : Set ℂ} (comp : IsCompact K) (axis : ∀z∈K,z.re=0 ∧ z≠0) :
    let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
    ∃δ : ℝ,0<δ ∧ ∀z∈Metric.cthickening δ K,0≤z.re →
      (fixedMatrix U V).det z≠0 ∧ (mixedMatrix U V κ μ).det z≠0 :=by
  let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
  let safe:Set ℂ:={z|0≤z.re → (fixedMatrix U V).det z≠0 ∧ (mixedMatrix U V κ μ).det z≠0}
  have Ksafe:K⊆interior safe:=by
    intro z e
    exact mem_interior_iff_mem_nhds.mpr (H.no_pinch_at_real_frequency F gp lp mp κ (axis z e).1 (axis z e).2)
  obtain ⟨δ,dp,c⟩:=comp.exists_cthickening_subset_open isOpen_interior Ksafe
  exact ⟨δ,dp,fun _ h=>interior_subset (c h)⟩

end StationaryHair
#print axioms StationaryHair.uniform_compact_band_collar
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
