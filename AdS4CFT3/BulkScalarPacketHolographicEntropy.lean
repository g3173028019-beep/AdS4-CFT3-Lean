import AdS4CFT3.BulkScalarPacketAbsolute
import AdS4CFT3.BulkScalarCoherentFisher

/-!
# Free-scalar coherent relative entropy as the sourced HRT area defect

Combine the actual subtracted area derivative, Cartesian Hamiltonian
constraint, cutoff KG stress, finite Weyl relative-entropy traces and
their continuum limits. The metric perturbation is linear in the
scalar stress, which is quadratic in the displacement. We keep the
vacuum disk modular generator and the specified Brown–York scheme.
No interacting algebraic JLMS identity is used as a premise.
-/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace AdS4CFT3.ScalarPacket
open BulkBallGravity BulkBallTomography

/-- The three Cauchy-slice FG metric perturbations, differentiability,
and integrability required by the geometric Gauss and tomography
theorems. No Einstein equation or first-law equality is stored here. -/
structure GeometricData (U : CauchyData) (d L G : ℝ) where
  xx : Field
  xy : Field
  yy : Field
  jetXX : SmoothJets xx
  jetXY : SmoothJets xy
  jetYY : SmoothJets yy
  contXX : fieldContinuous xx
  contXY : fieldContinuous xy
  contYY : fieldContinuous yy
  currentC : ∀a b R,0<R → ContDiff ℝ 1 (metricCurrent a b R xx xy yy)
  geoM : Measurable (geometricStress L G xx xy yy)
  packetM : Measurable (measuredStress (proper U L d))
  geoI : Integrable (geometricStress L G xx xy yy) cartMeasure
  packetI : Integrable (measuredStress (proper U L d)) cartMeasure

def GeometricData.areaDefect {U : CauchyData} {d L G : ℝ} (g : GeometricData U d L G) (a b R : ℝ) :=
  wardEnergy L G g.xx g.yy a b R-deriv (offcenterEntropy L G a b R g.xx g.xy g.yy) 0

def GeometricData.sourced {U : CauchyData} {d L G : ℝ} (g : GeometricData U d L G) : Prop :=
  ∀ᵐ P ∂cartMeasure,fgScalar L g.xx g.xy g.yy P.1 P.2.1 P.2.2=16*π*G*proper U L d P.1 P.2.1 P.2.2

theorem all_disk_gauss {U : CauchyData} {d L G : ℝ} (g : GeometricData U d L G) (lp : 0<L) (gp : 0<G) :
    (∀a b R,0<R → g.areaDefect a b R=fullStressIntegral U L R d a b) ↔ g.sourced :=
  scalar_hamiltonian_iff U d lp gp g.jetXX g.jetXY g.jetYY g.contXX g.contXY g.contYY
    g.currentC g.geoM g.packetM g.geoI g.packetI

theorem all_disks_read_positive_energy {U : CauchyData} {d L G : ℝ} (g : GeometricData U d L G)
    (lp : 0<L) (gp : 0<G) (D : 3/2<d) :
    (∀a b R,0<R → g.areaDefect a b R=squareEnergy U L R d a b) ↔ g.sourced := by
  rw [←all_disk_gauss g lp gp]
  constructor <;> intro h a b R rp
  · rw [true_matter_energy U L d a b lp rp D]; exact h a b R rp
  · rw [←true_matter_energy U L d a b lp rp D]; exact h a b R rp

theorem relative_equals_area_defect {U : CauchyData} {d L G R a b : ℝ} (g : GeometricData U d L G)
    (lp : 0<L) (gp : 0<G) (rp : 0<R) (D : 3/2<d) (E : g.sourced)
    (F : WeylCuts U L R d a b) :
    Tendsto F.relative (𝓝[>] 0) (𝓝 (g.areaDefect a b R)) := by
  rw [(all_disks_read_positive_energy g lp gp D).mpr E a b R rp]
  exact true_relative_limit F lp rp D.le

/-- Nonzero Cauchy data at an interior point force a strict holographic
area-entropy deficit on that very disk, not merely on some disk. -/
theorem strict_boundary_defect {U : CauchyData} {d L G R a b : ℝ} (g : GeometricData U d L G)
    (lp : 0<L) (gp : 0<G) (rp : 0<R) (D : 3/2<d) (E : g.sourced) {p : Point}
    (h : p∈openWedge a b R) (exc : U.amp p≠0 ∨ U.vel p≠0) :
    0<g.areaDefect a b R := by
  rw [(all_disks_read_positive_energy g lp gp D).mpr E a b R rp]
  exact detectable_packet U lp rp D.le a b h exc

/-- Conversely, equality of the actual coherent relative traces with
the HRT/boundary readouts for every disk implies the sourced local
Hamiltonian constraint. -/
theorem all_relative_readouts_force_gravity {U : CauchyData} {d L G : ℝ} (g : GeometricData U d L G)
    (lp : 0<L) (gp : 0<G) (D : 3/2<d)
    (F : ∀a b R,0<R → WeylCuts U L R d a b)
    (read : ∀a b R (rp:0<R),Tendsto (F a b R rp).relative (𝓝[>] 0) (𝓝 (g.areaDefect a b R))) :
    g.sourced := by
  apply (all_disks_read_positive_energy g lp gp D).mp
  intro a b R rp; exact tendsto_nhds_unique (read a b R rp) (true_relative_limit (F a b R rp) lp rp D.le)

/-- In the BF no-log case the same *bare* Brown–York/HRT defect
requires the explicit finite contact to match the improved charge.
This does not claim a universal matter-independent choice of boundary
stress in other ensembles. -/
theorem threshold_readout {U : CauchyData} {L G R a b : ℝ} (g : GeometricData U (3/2) L G)
    (lp : 0<L) (gp : 0<G) (rp : 0<R) (E : g.sourced) (F : WeylCuts U L R (3/2) a b) :
    Tendsto F.relative (𝓝[>] 0) (𝓝 (g.areaDefect a b R+bfterm U L R a b)) := by
  rw [(all_disk_gauss g lp gp).mpr E a b R rp,true_bf_matter_energy U L a b lp rp]
  exact true_relative_limit F lp rp (le_refl _)

#print axioms relative_equals_area_defect
#print axioms all_relative_readouts_force_gravity
#print axioms threshold_readout
end AdS4CFT3.ScalarPacket
