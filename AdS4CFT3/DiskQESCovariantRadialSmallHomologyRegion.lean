import AdS4CFT3.DiskQESCovariantRadialSmallActualRadius
import AdS4CFT3.DiskQESCovariantRadialSolidCompact
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Actual compact spatial homology-region witness of the radial saddle

The true reparameterized cap radius determines a compact spatial
solid under the actual disk, not an abstract assumed homology
region. Its topological frontier in the spatial chart consists
exactly of the actual disk's spatial image and the fixed boundary
disk at z=0 of radius exp(u). The tip collapses to a point, not
an additional top face. Lifting this precise solid by the actual
ambient achronal TimeGraph yields the geometric homology-region
witness in that slice; no global maximin/area minimality assertion
or singular-homology chain theorem is substituted.
-/
noncomputable section
open Real Set
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def spatialTriple (p : UpperCoord):SolidPoint:=(p.x,p.y,p.z)

def SmallActualCovariantRadialSolution.actualSpatialSolid {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):Set SolidPoint :=
  radialSolid (S.axisHeight u) (S.capRadiusAtDepth u)

def SmallActualCovariantRadialSolution.actualSpatialCap {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):Set SolidPoint :=
  {p | ∃t∈Icc (0:ℝ) 1,∃φ:ℝ,p=spatialTriple (S.actualEvent u t φ).spatial}

def boundarySpatialDisk (u : ℝ):Set SolidPoint :=
  {p|solidDepth p=0 ∧ solidRadiusSq p≤(exp u)^2}

theorem SmallActualCovariantRadialSolution.actual_spatial_cap_subset_side {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    S.actualSpatialCap u⊆radialSolidSide (S.axisHeight u) (S.capRadiusAtDepth u) := by
  rintro p ⟨t,T,φ,rfl⟩
  have E:solidDepth (spatialTriple (S.actualEvent u t φ).spatial)=exp u*S.dimensionlessDepth t:=
    S.actual_spatial_depth u t φ
  have X:solidRadiusSq (spatialTriple (S.actualEvent u t φ).spatial)=rho t (u+S.height t)^2:=
    S.actual_cap_radius_sq u t φ
  have H:S.dimensionlessDepth t∈Icc (0:ℝ) (S.dimensionlessDepth 1):=by
    rw [←S.depth_range]
    exact ⟨t,T,rfl⟩
  change solidDepth (spatialTriple (S.actualEvent u t φ).spatial)∈Icc (0:ℝ) (S.axisHeight u) ∧
    solidRadiusSq (spatialTriple (S.actualEvent u t φ).spatial)=
      (S.capRadiusAtDepth u (solidDepth (spatialTriple (S.actualEvent u t φ).spatial)))^2
  rw [E,X,S.cap_radius_actual_depth u T]
  exact ⟨⟨mul_nonneg (exp_nonneg _) H.1,mul_le_mul_of_nonneg_left H.2 (exp_nonneg _)⟩,rfl⟩

theorem SmallActualCovariantRadialSolution.radial_side_subset_actual_cap {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    radialSolidSide (S.axisHeight u) (S.capRadiusAtDepth u)⊆S.actualSpatialCap u := by
  intro p P
  have Z:solidDepth p∈Icc (0:ℝ) (S.axisHeight u):=P.1
  let t:=S.scaledDepthInverse u (solidDepth p)
  have T:t∈Icc (0:ℝ) 1:=S.scaled_depth_inverse_range u Z
  have E:exp u*S.dimensionlessDepth t=solidDepth p:=S.scaled_depth_at_range u Z
  have R:rho t (u+S.height t)=S.capRadiusAtDepth u (solidDepth p):=rfl
  let w:ℂ:=⟨p.1,p.2.1⟩
  have W:‖w‖^2=solidRadiusSq p:=by
    rw [Complex.sq_norm,Complex.normSq_apply]
    unfold w solidRadiusSq
    dsimp
    ring
  have Q:‖w‖=rho t (u+S.height t):=by
    apply (sq_eq_sq₀ (norm_nonneg _) (by unfold rho;positivity)).mp
    rw [W,R]
    exact P.2
  let φ:=Complex.arg w
  have X:rho t (u+S.height t)*cos φ=p.1:=by rw [←Q];exact Complex.norm_mul_cos_arg w
  have Y:rho t (u+S.height t)*sin φ=p.2.1:=by rw [←Q];exact Complex.norm_mul_sin_arg w
  refine ⟨t,T,φ,?_⟩
  have Z0:(S.actualEvent u t φ).spatial.z=solidDepth p:=(S.actual_spatial_depth u t φ).trans E
  unfold spatialTriple
  change p=(rho t (u+S.height t)*cos φ,rho t (u+S.height t)*sin φ,(S.actualEvent u t φ).spatial.z)
  rw [X,Y,Z0]
  rfl

theorem SmallActualCovariantRadialSolution.actual_spatial_cap_exact_side {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    S.actualSpatialCap u=radialSolidSide (S.axisHeight u) (S.capRadiusAtDepth u) :=
  Subset.antisymm (S.actual_spatial_cap_subset_side u) (S.radial_side_subset_actual_cap u)

theorem SmallActualCovariantRadialSolution.actual_spatial_solid_compact {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    IsCompact (S.actualSpatialSolid u):=radial_solid_compact (S.cap_radius_continuous u)

theorem SmallActualCovariantRadialSolution.actual_spatial_solid_frontier {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    frontier (S.actualSpatialSolid u)=boundarySpatialDisk u∪S.actualSpatialCap u := by
  unfold SmallActualCovariantRadialSolution.actualSpatialSolid
  rw [radial_solid_frontier_exact (S.axis_height_pos u) (S.cap_radius_continuous u)
    (fun z Z=>S.cap_radius_positive u Z) (S.cap_radius_tip u),←S.actual_spatial_cap_exact_side u]
  congr 1
  unfold radialSolidBase boundarySpatialDisk
  rw [S.cap_radius_base u]

def SmallActualCovariantRadialSolution.ambientLiftTriple {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) (p : SolidPoint):Event:=
  (S.smoothAmbientTimeGraph u).lift ⟨p.1,p.2.1,p.2.2⟩

theorem SmallActualCovariantRadialSolution.ambient_lift_of_cap {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    S.ambientLiftTriple u (spatialTriple (S.actualEvent u t φ).spatial)=S.actualEvent u t φ:=
  S.smooth_ambient_matches_event u T φ

theorem SmallActualCovariantRadialSolution.ambient_lift_boundary_time {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {p : SolidPoint} (P : p∈boundarySpatialDisk u):
    (S.ambientLiftTriple u p).time=0 := by
  change S.smoothAmbientVerticalTime u (solidDepth p)=0
  rw [P.1,S.smooth_ambient_boundary_time_zero u]

#print axioms SmallActualCovariantRadialSolution.actual_spatial_solid_frontier
#print axioms SmallActualCovariantRadialSolution.ambient_lift_of_cap
end AdS4CFT3.DiskQES.Covariant
