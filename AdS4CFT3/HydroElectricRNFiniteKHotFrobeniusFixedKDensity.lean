import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFixedKNoStaticPole
import AdS4CFT3.HydroElectricRNFiniteKPolarLongitudinal
/-!
# Entire longitudinal density readout pole-free near s=0 at fixed K
Both actual finite-K physical polar response branches exist
on a common genuine complex frequency disk. Their linear
density readout matrix is analytic there and agrees with
the original causal CFT density response, without any
small-momentum condition.
-/
noncomputable section
set_option maxHeartbeats 165000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def fixedDensityCurve (a K ν:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):Readout:=
  AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.response
    (a:ℂ) (K:ℂ) (ν:ℂ) (rootP a K:ℂ) (rootM a K:ℂ)
    (-fixedPolarResponse a K (rootP a K) ha hot s)
    (-fixedPolarResponse a K (rootM a K) ha hot s)

structure FixedBothPolarDomain (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):Prop where
  plus:s∈fixedKDomain a K (rootP a K) ha hot
  minus:s∈fixedKDomain a K (rootM a K) ha hot
  plusNZ:fixedPolarSource a K (rootP a K) ha hot s≠0
  minusNZ:fixedPolarSource a K (rootM a K) ha hot s≠0

theorem fixed_both_polar_no_pole_disk {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K):
    ∃δ:ℝ,0<δ∧∀s∈ball (0:ℂ) δ,FixedBothPolarDomain a K ha.le hot s:=by
  obtain ⟨p,P,HP⟩:=actual_fixed_K_polar_no_pole_disk ha hot K0 (roots ha.le K0.le).1
  obtain ⟨m,M,HM⟩:=actual_fixed_K_polar_no_pole_disk ha hot K0 (roots ha.le K0.le).2
  refine ⟨min p m,lt_min P M,?_⟩
  intro s S
  obtain ⟨P0,PN,_⟩:=HP s (ball_subset_ball (min_le_left _ _) S)
  obtain ⟨M0,MN,_⟩:=HM s (ball_subset_ball (min_le_right _ _) S)
  exact ⟨P0,M0,PN,MN⟩

theorem fixed_density_causal {a K ν:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) {s:ℂ}
    (P:FixedBothPolarDomain a K ha.le hot s) (S:s∈closedRight):
    fixedDensityCurve a K ν ha.le hot s=Polar.densityResponse ha.le hot K0 S ν:=by
  unfold fixedDensityCurve Polar.densityResponse
  rw [actual_fixed_K_physical_response ha hot K0 (roots ha.le K0.le).1 S P.plus P.plusNZ,
    actual_fixed_K_physical_response ha hot K0 (roots ha.le K0.le).2 S P.minus P.minusNZ]
  simp only [Polar.response,neg_neg]
  rfl

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
