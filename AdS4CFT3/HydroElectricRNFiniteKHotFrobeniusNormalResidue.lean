import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhysicalSourceContinuity
import AdS4CFT3.HydroElectricRNNormalResidueWardCore
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusDensityContinuation
import AdS4CFT3.HydroElectricRNFiniteKPolarFullWard
/-!
# Exact six-source full UV normal-coefficient residues
The true invariant density Laurent coefficients are pulled
back to all six ordinary metric/electric Dirichlet sources.
Frequency-dependent invariant source combinations are evaluated
at the actual pole. Local source/contact terms have zero
residue, and all four remaining normal coefficients satisfy
the homogeneous UV Ward rows at that exact frequency.
The normalization here is the original EJL normal data.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def continuedNormalCurve (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources) (s:ℂ):NormalCoefficients:=
  let R:=continuedDensityCurve F.a F.K F.μ F.apos.le F.hot s
  let h:=F.h M s
  let z:=F.z A s
  wardReadout F.a F.q (F.w s) M A
    (fullEnergy F.a R M h z) (fullCharge F.a F.K F.μ R M h z)

theorem continued_full_density_residue {F:PhysicalFamily} {s:ℂ} {Q:Readout}
    (H:DensityResidueAt (continuedDensityCurve F.a F.K F.μ F.apos.le F.hot) s Q)
    (M:MetricSources) (A:ElectricSources):
    let E:=Q.energy (F.h M s) (F.z A s)
    let J:=Q.charge (F.h M s) (F.z A s)
    Tendsto (fun w=>(w-s)*(continuedNormalCurve F M A w).tt) (𝓝[≠] s) (𝓝 E)∧
    Tendsto (fun w=>(w-s)*(continuedNormalCurve F M A w).a_t) (𝓝[≠] s) (𝓝 J):=by
  dsimp only
  have HC:=physical_metric_source_cont F M
  have ZC:=physical_electric_source_cont F A
  have HC0:ContinuousAt (F.h M) s:=HC.continuousAt
  have ZC0:ContinuousAt (fun w=>F.z A w) s:=ZC.continuousAt
  have E:=density_residue_energy_varying H HC0 ZC0
  have J:=density_residue_charge_varying H HC0 ZC0
  have C:=physical_charge_contact_cont F M
  exact ⟨residue_add_continuous_contact E continuousAt_const,
    residue_add_continuous_contact J C.continuousAt⟩

theorem continued_all_normal_residues {F:PhysicalFamily} {s:ℂ} {Q:Readout}
    (H:DensityResidueAt (continuedDensityCurve F.a F.K F.μ F.apos.le F.hot) s Q)
    (M:MetricSources) (A:ElectricSources):
    NormalResidueAt (continuedNormalCurve F M A) s
      (normalResidue F.q (F.w s) (Q.energy (F.h M s) (F.z A s)) (Q.charge (F.h M s) (F.z A s))):=by
  let P:=continuedNormalCurve F M A
  let f:=fun z=>(P z).tt
  let g:=fun z=>(P z).a_t
  have W:ContinuousAt (F.w) s:=(physical_frequency_cont F).continuousAt
  obtain ⟨ER,JR⟩:=continued_full_density_residue H M A
  have C:NormalResidueAt (fun z=>wardReadout F.a F.q (F.w z) M A (f z) (g z)) s
      (normalResidue F.q (F.w s) (Q.energy (F.h M s) (F.z A s)) (Q.charge (F.h M s) (F.z A s))):=
    ward_normal_residue W ER JR M A
  exact C

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
