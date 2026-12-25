import AdS4CFT3.DiskBlackBraneSmoothCylinderFlow

/-!
# Relative variational perimeter in the actual AdS₄ spatial metric

Tests are full, three-component, C¹ periodic flux densities on the cylinder;
they may depend on azimuth, radius, and proper depth. The comass constraint
is in the black-brane metric, not the flat coordinate norm. Boundary flux
is subtracted at the fixed caps and side walls of the prescribed subgraph
trace. This gives a local dual perimeter formulation with no competitor
surface parametrization. Infinite-perimeter masks need not be assigned
a finite real supremum.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

structure CylProbe where
  radial : SpatialPoint→ℝ
  azimuth : SpatialPoint→ℝ
  vert : SpatialPoint→ℝ

namespace CylProbe

def divergence (T : CylProbe) (φ ρ z : ℝ) :=
  deriv (fun x=>T.radial (φ,x,z)) ρ+deriv (fun x=>T.azimuth (x,ρ,z)) φ+deriv (fun x=>T.vert (φ,ρ,x)) z

structure Admissible {M R : ℝ} (B : ExteriorBox M R) (T : CylProbe) : Prop where
  smooth : ∀φ∈Icc 0 (2*π),∀ρ∈Icc B.a B.b,∀z∈Icc B.lower B.upper,
    ContDiffAt ℝ 1 T.radial (φ,ρ,z) ∧ ContDiffAt ℝ 1 T.azimuth (φ,ρ,z) ∧ ContDiffAt ℝ 1 T.vert (φ,ρ,z)
  unit : ∀φ∈Icc 0 (2*π),∀ρ∈Icc B.a B.b,∀z∈Icc B.lower B.upper,
    (T.radial (φ,ρ,z)/(ρ*opticalDensity M z))^2+(T.azimuth (φ,ρ,z)/opticalDensity M z)^2+
      (T.vert (φ,ρ,z)/(ρ/z^2))^2≤1
  seam : ∀ρ∈Icc B.a B.b,∀z∈Icc B.lower B.upper,T.azimuth (0,ρ,z)=T.azimuth (2*π,ρ,z)

def wall {M R : ℝ} (T : CylProbe) (B : ExteriorBox M R) (φ : ℝ) :=
  cylinderWallFlux B (fun x z=>T.radial (φ,x,z)) (fun x z=>T.vert (φ,x,z))

def occupiedColumn {M R : ℝ} (T : CylProbe) (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) (φ ρ : ℝ) :=
  ∫z in B.lower..B.upper,θ φ ρ z*T.divergence φ ρ z
def rayScore {M R : ℝ} (T : CylProbe) (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) (φ : ℝ) :=
  (∫ρ in B.a..B.b,T.occupiedColumn B θ φ ρ)-T.wall B φ
def score {M R : ℝ} (T : CylProbe) (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) :=
  ∫φ in 0..2*π,T.rayScore B θ φ

structure IntegrableFor {M R : ℝ} (T : CylProbe) (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) : Prop where
  columns : ∀φ∈Icc 0 (2*π),∀ρ∈Icc B.a B.b,IntervalIntegrable (fun z=>θ φ ρ z*T.divergence φ ρ z) volume B.lower B.upper
  rays : ∀φ∈Icc 0 (2*π),IntervalIntegrable (T.occupiedColumn B θ φ) volume B.a B.b
  total : IntervalIntegrable (T.rayScore B θ) volume 0 (2*π)

end CylProbe

def trueProbe (M R : ℝ) : CylProbe where
  radial q := horizontalFlow M R q.2.1 q.2.2
  azimuth _ := 0
  vert q := verticalFlow M R q.2.1 q.2.2

theorem trueProbe_admissible {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) :
    (trueProbe M R).Admissible B := by
  constructor
  · intro φ _ ρ hx z hz
    have H := flow_spatial_smooth (p:=(φ,ρ,z)) hM hr (B.radial_mem hx) (B.exterior_mem hM hz)
    exact ⟨H.1,contDiffAt_const,H.2⟩
  · intro φ _ ρ hx z hz
    simpa only [trueProbe,zero_div,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] using
      (flow_normalized_unit hM hr (B.radial_mem hx) (B.exterior_mem hM hz)).le
  · intro _ _ _ _; rfl

theorem trueProbe_divergence {M R ρ z : ℝ} (hM : 0≤M) (hr : 0<R) (hx : ρ∈Ioo (0:ℝ) R) (Z : z∈exteriorHeight M) (φ : ℝ) :
    (trueProbe M R).divergence φ ρ z=cylinderDivergence M R ρ z := by
  unfold CylProbe.divergence trueProbe
  rw [deriv_const,add_zero]; exact true_flow_divergence hM hr hx Z

theorem trueProbe_column {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {ρ : ℝ} (hx : ρ∈Icc B.a B.b)
    (θ : ℝ→ℝ→ℝ→ℝ) (φ : ℝ) : (trueProbe M R).occupiedColumn B θ φ ρ=fillColumn B (θ φ) ρ := by
  apply intervalIntegral.integral_congr
  intro z hz; rw [uIcc_of_le B.deep.le] at hz
  exact congrArg (fun d=>θ φ ρ z*d) (trueProbe_divergence hM hr (B.radial_mem hx) (B.exterior_mem hM hz) φ)

theorem trueProbe_score_slice {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R)
    (θ : ℝ→ℝ→ℝ→ℝ) (φ : ℝ) : (trueProbe M R).rayScore B θ φ=
    (∫ρ in B.a..B.b,fillColumn B (θ φ) ρ)-cylinderWallFlux B (horizontalFlow M R) (verticalFlow M R) := by
  unfold CylProbe.rayScore; congr 1
  apply intervalIntegral.integral_congr
  intro ρ hx; rw [uIcc_of_le B.radial.le] at hx; exact trueProbe_column B hM hr hx θ φ

def fluxScores {M R : ℝ} (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) : Set ℝ :=
  {s | ∃T:CylProbe,T.Admissible B ∧ T.IntegrableFor B θ ∧ T.score B θ=s}
def relativeDualPerimeter {M R : ℝ} (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ→ℝ) := sSup (fluxScores B θ)

#print axioms trueProbe_admissible
end AdS4CFT3.DiskThermal.BlackBrane
