import AdS4CFT3.HydroElectricRNRawNormalResidueCore
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusNormalResidue
import AdS4CFT3.HydroElectricRNFiniteKPolarCovariantAnalytic
/-!
# Genuine covariant physical stress/current pole residues
Use the existing exact raw metric/gauge dictionary and
covariant boundary-frame contact corrections. These local
terms have no contribution to the Laurent coefficients.
The true continued physical normal-data residue therefore
determines every original mixed stress and contravariant
current entry. Renormalized overall cT,cJ normalization
is explicit, as in the established boundary one-point map.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def continuedRawNormalCurve (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources) (s:ℂ):NormalCoefficients:=
  let P:=continuedNormalCurve F M A s
  rawWardReadout F.a F.μ F.q (F.w s) M A P.tt P.a_t

def continuedPhysicalBoundaryCurve (F:PhysicalFamily) (cT cJ:ℂ) (M:MetricSources) (A:ElectricSources)
    (i:PhysicalBoundaryIndex) (s:ℂ):ℂ:=
  boundaryVariation F.a F.μ cT cJ M (continuedRawNormalCurve F M A s) i

def physicalBoundaryResidue (cT cJ:ℂ) (P:NormalCoefficients):PhysicalBoundaryIndex→ℂ
  | .Ttt=>cT*P.tt
  | .Ttx=> -cT*P.tx
  | .Txt=>cT*P.tx
  | .Txx=>cT*P.xx
  | .Tyy=>cT*P.yy
  | .Jt=> -cJ*P.a_t
  | .Jx=>cJ*P.a_x

theorem continued_raw_normal_residue {F:PhysicalFamily} {s:ℂ} {Q:Readout}
    (H:DensityResidueAt (continuedDensityCurve F.a F.K F.μ F.apos.le F.hot) s Q)
    (M:MetricSources) (A:ElectricSources):
    NormalResidueAt (continuedRawNormalCurve F M A) s
      (normalResidue F.q (F.w s) (Q.energy (F.h M s) (F.z A s)) (Q.charge (F.h M s) (F.z A s))):=by
  let P:=continuedNormalCurve F M A
  let f:=fun z=>(P z).tt
  let g:=fun z=>(P z).a_t
  have W:ContinuousAt (F.w) s:=(physical_frequency_cont F).continuousAt
  have R:=continued_all_normal_residues H M A
  have R0:NormalResidueAt (fun z=>wardReadout F.a F.q (F.w z) M A (f z) (g z)) s
      (normalResidue F.q (F.w s) (Q.energy (F.h M s) (F.z A s)) (Q.charge (F.h M s) (F.z A s))):=R
  exact raw_ward_residue_of_printed (μ:=(F.μ:ℂ)) W M A R0

theorem actual_continued_physical_boundary_residue {F:PhysicalFamily} {s:ℂ} {Q:Readout}
    (H:DensityResidueAt (continuedDensityCurve F.a F.K F.μ F.apos.le F.hot) s Q)
    (cT cJ:ℂ) (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):
    Tendsto (fun z=>(z-s)*continuedPhysicalBoundaryCurve F cT cJ M A i z) (𝓝[≠] s)
      (𝓝 (physicalBoundaryResidue cT cJ
        (normalResidue F.q (F.w s) (Q.energy (F.h M s) (F.z A s)) (Q.charge (F.h M s) (F.z A s))) i)):=by
  have R:=continued_raw_normal_residue H M A
  cases i
  · apply (R.tt.const_mul cT).congr
    intro z;unfold continuedPhysicalBoundaryCurve boundaryVariation;ring
  · apply (R.tx.const_mul (-cT)).congr
    intro z;unfold continuedPhysicalBoundaryCurve boundaryVariation;ring
  · apply ((residue_add_continuous_contact R.tx (continuousAt_const (y:=(1+(F.a:ℂ))*M.tx))).const_mul cT).congr
    intro z;unfold continuedPhysicalBoundaryCurve boundaryVariation;ring
  · apply (R.xx.const_mul cT).congr
    intro z;unfold continuedPhysicalBoundaryCurve boundaryVariation;ring
  · apply (R.yy.const_mul cT).congr
    intro z;unfold continuedPhysicalBoundaryCurve boundaryVariation;ring
  · apply ((residue_add_continuous_contact R.a_t (continuousAt_const (y:=(F.μ:ℂ)*M.tt))).const_mul (-cJ)).congr
    intro z;unfold continuedPhysicalBoundaryCurve boundaryVariation;ring
  · apply ((residue_add_continuous_contact R.a_x (continuousAt_const (y:= -(F.μ:ℂ)*M.tx))).const_mul cJ).congr
    intro z;unfold continuedPhysicalBoundaryCurve boundaryVariation;ring

theorem continued_physical_boundary_causal (F:PhysicalFamily) {s:ℂ}
    (P:shearPhysicalP F.a F.K s∈shearJointDomain F.a F.apos.le F.hot)
    (Q:photonContinuedP F.a F.K s∈photonJointDomain F.a F.apos.le F.hot)
    (N:soundRobinSource F.a F.K F.apos.le F.hot s≠0)
    (M0:incoherentRobinSource F.a F.K F.apos.le F.hot s≠0)
    (S:s∈closedRight) (cT cJ:ℂ) (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):
    continuedPhysicalBoundaryCurve F cT cJ M A i s=F.actualBoundary S cT cJ M A i:=by
  have R:continuedDensityCurve F.a F.K F.μ F.apos.le F.hot s=F.densities S:=
    continued_density_causal F.apos F.hot F.Kpos P Q N M0 S
  have E:continuedNormalCurve F M A s=F.normal S M A:=by
    unfold continuedNormalCurve PhysicalFamily.normal
    dsimp only
    rw [R]
  unfold continuedPhysicalBoundaryCurve PhysicalFamily.actualBoundary continuedRawNormalCurve PhysicalFamily.rawNormal
  dsimp only
  rw [E]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
