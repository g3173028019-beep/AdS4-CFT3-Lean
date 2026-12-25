import AdS4CFT3.ThermalHairPolarDynamicFullPhysicalRobinReadouts
import AdS4CFT3.ThermalHairPolarSpectralBrownYork

/-!
# The original Brown–York dictionary evaluated on the actual global physical response

The original five-channel stress formula receives a BF value
at unit scale and then adds log(mu) times the source. The
actual physical incoming families here already read beta
at scale mu, so the unit-scale conversion must be made
exactly once. With that conversion the original Dirichlet and
mixed finite-contact stress fields, including the undivided
energy from the physical trace, are genuine analytic
functions of the actual driven traces wherever the respective
source determinant is nonzero. The meromorphic coordinate
readouts use the same physical bulk incoming columns.

This endpoint identifies the exact boundary-channel dictionary
on the actual finite-hair response; the earlier original
radial-gauge cutoff tensor theorem supplies its physical
renormalization on the realized ordered branch.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex Window
open scoped Topology
namespace FullAnalyticIncomingSource
variable {P:PhysicalWeylProblem} (A:FullAnalyticIncomingSource P)

def dirichletBoundaryChannels (m α:ℂ):BoundaryChannels:=
  ⟨fun _=>m,A.drivenShear m α,A.drivenCurrent m α,fun _=>α,
    fun z=>A.drivenScalar m α z-(Real.log P.mu:ℂ)*α⟩

def robinBoundaryChannels (κ:ℝ) (m j:ℂ):BoundaryChannels:=
  ⟨fun _=>m,A.robinShear κ m j,A.robinCurrent κ m j,A.robinScalar κ m j,
    fun z=>A.robinValue κ m j z-(Real.log P.mu:ℂ)*A.robinScalar κ m j z⟩

theorem dirichlet_channel_physical_BF_scale (m α z:ℂ):
    (A.dirichletBoundaryChannels m α).betaAt P.mu z=A.drivenScalar m α z:=by
  simp [dirichletBoundaryChannels,BoundaryChannels.betaAt]

theorem robin_channel_physical_BF_scale (κ:ℝ) (m j z:ℂ):
    (A.robinBoundaryChannels κ m j).betaAt P.mu z=A.robinValue κ m j z:=by
  simp [robinBoundaryChannels,BoundaryChannels.betaAt]

theorem dirichlet_channels_actual_physical_trace (m α:ℂ)
    {z:ℂ} (zp:0<z.re) (D:A.toAnalyticIncomingSource.dirichletDet z≠0):
    let U:=A.dirichletBoundaryChannels m α
    ∃w:ℝ→Cell,IncomingPacket P z (U.m z) (U.alpha z) (U.betaAt P.mu z) w∧
      MetricTrace z w (U.m z) (U.h z) (U.j z):=by
  dsimp only
  rw [show (A.dirichletBoundaryChannels m α).betaAt P.mu z=A.drivenScalar m α z from
    A.dirichlet_channel_physical_BF_scale m α z]
  exact A.actual_driven_full_trace m α zp D

theorem robin_channels_actual_physical_trace (κ:ℝ) (m j:ℂ)
    {z:ℂ} (zp:0<z.re) (D:A.toAnalyticIncomingSource.robinDet κ z≠0):
    let U:=A.robinBoundaryChannels κ m j
    ∃w:ℝ→Cell,IncomingPacket P z (U.m z) (U.alpha z) (U.betaAt P.mu z) w∧
      MetricTrace z w (U.m z) (U.h z) (U.j z)∧U.source κ P.mu z=j:=by
  obtain ⟨w,W,MT,e⟩:=A.actual_Robin_driven_full_trace κ m j zp D
  let U:=A.robinBoundaryChannels κ m j
  have beta:=A.robin_channel_physical_BF_scale κ m j z
  have src:U.source κ P.mu z=j:=by
    unfold BoundaryChannels.source
    rw [beta]
    exact e
  refine ⟨w,?_,MT,src⟩
  rw [beta]
  exact W

theorem dirichlet_channels_analytic (m α:ℂ) {z:ℂ} (zp:0<z.re)
    (D:A.toAnalyticIncomingSource.dirichletDet z≠0):
    (A.dirichletBoundaryChannels m α).IsAnalyticAt z:=
  ⟨analyticAt_const,A.driven_readout_analytic A.hAnalytic m α zp D,
    A.driven_readout_analytic A.jAnalytic m α zp D,analyticAt_const,
    (A.driven_readout_analytic A.βAnalytic m α zp D).sub analyticAt_const⟩

theorem robin_channels_analytic (κ:ℝ) (m j:ℂ) {z:ℂ} (zp:0<z.re)
    (D:A.toAnalyticIncomingSource.robinDet κ z≠0):
    (A.robinBoundaryChannels κ m j).IsAnalyticAt z:=
  ⟨analyticAt_const,A.robin_readout_analytic A.hAnalytic κ m j zp D,
    A.robin_readout_analytic A.jAnalytic κ m j zp D,
    A.robin_readout_analytic A.αAnalytic κ m j zp D,
    (A.robin_readout_analytic A.βAnalytic κ m j zp D).sub
      (analyticAt_const.mul (A.robin_readout_analytic A.αAnalytic κ m j zp D))⟩

theorem actual_dirichlet_BrownYork_analytic (m α A₀ B₀:ℂ)
    {z:ℂ} (zp:0<z.re) (D:A.toAnalyticIncomingSource.dirichletDet z≠0):
    AnalyticAt ℂ ((A.dirichletBoundaryChannels m α).dirFields P.g P.lam A₀ B₀ P.mu) z:=
  (BoundaryChannels.all_stress_analytic (A.dirichlet_channels_analytic m α zp D) P.g P.lam A₀ B₀ 0 P.mu).1

theorem actual_robin_BrownYork_analytic (κ:ℝ) (m j A₀ B₀:ℂ)
    {z:ℂ} (zp:0<z.re) (D:A.toAnalyticIncomingSource.robinDet κ z≠0):
    AnalyticAt ℂ ((A.robinBoundaryChannels κ m j).mixFields P.g P.lam A₀ B₀ κ P.mu) z:=
  (BoundaryChannels.all_stress_analytic (A.robin_channels_analytic κ m j zp D) P.g P.lam A₀ B₀ κ P.mu).2.1

theorem actual_robin_BrownYork_pressure_trace (κ:ℝ) (m j A₀ B₀:ℂ)
    {z:ℂ} (zp:0<z.re) (D:A.toAnalyticIncomingSource.robinDet κ z≠0):
    let U:=A.robinBoundaryChannels κ m j
    let S:=U.mixFields P.g P.lam A₀ B₀ κ P.mu z
    S 2=(1+(P.lam:ℂ)/2)*U.sigma z-z*U.current z+2*(P.g:ℂ)*A₀*j ∧
    -S 3+2*S 2=2*(P.g:ℂ)*(A₀*U.alpha z+(3/2)*(((κ:ℂ)*A₀-B₀)*U.alpha z+A₀*j)):=by
  obtain ⟨_,_,_,J⟩:=A.robin_channels_actual_physical_trace κ m j zp D
  have F:=(A.robinBoundaryChannels κ m j).scheme_stress P.g P.lam A₀ B₀ κ P.mu z
  rw [J] at F
  exact F

theorem actual_dirichlet_BrownYork_no_offaxis_pole (B:WeylBackground P)
    (m α A₀ B₀:ℂ) {z:ℂ} (zp:0<z.re) (zi:z.im≠0):
    AnalyticAt ℂ ((A.dirichletBoundaryChannels m α).dirFields P.g P.lam A₀ B₀ P.mu) z:=
  A.actual_dirichlet_BrownYork_analytic m α A₀ B₀ zp
    (A.toAnalyticIncomingSource.dirichlet_nonzero_offaxis B zp zi)

theorem actual_robin_BrownYork_no_growth_pole (B:WeylBackground P)
    (κ:ℝ) (m j A₀ B₀:ℂ) {z:ℂ} (zp:0<z.re) (stable:¬RealRobinMode P κ z):
    AnalyticAt ℂ ((A.robinBoundaryChannels κ m j).mixFields P.g P.lam A₀ B₀ κ P.mu) z:=
  A.actual_robin_BrownYork_analytic κ m j A₀ B₀ zp
    (fun e=>stable ((A.toAnalyticIncomingSource.robin_mode_iff B zp κ).mpr e))

end FullAnalyticIncomingSource
#print axioms FullAnalyticIncomingSource.actual_dirichlet_BrownYork_analytic
#print axioms FullAnalyticIncomingSource.actual_robin_BrownYork_analytic
#print axioms FullAnalyticIncomingSource.actual_robin_BrownYork_pressure_trace
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
