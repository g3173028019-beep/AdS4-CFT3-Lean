import AdS4CFT3.DiskBlackBranePlanarAreaMetric

/-!
# The Eulerian subcalibration in a compact exterior cylinder

In cylindrical coordinates the two nonzero flux densities are
Xᵣ=ρ nᵣ(ρ) B(z)/z² and X_z=ρ n_z(ρ)/z². Their coordinate divergence
equals ρ(B/z²)n_z(κ(z)−κ(h)). It changes sign exactly at the true
leaf, independently of any parametrization of a competing surface.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def horizontalFlow (M R ρ z : ℝ) := ρ*leafNormalR M R ρ*opticalDensity M z
def verticalFlow (M R ρ z : ℝ) := ρ*leafNormalZ M R ρ*(1/z^2)
def cylinderDivergence (M R ρ z : ℝ) := ρ*reducedDivergence M R ρ z

structure ExteriorBox (M R : ℝ) where
  a : ℝ
  b : ℝ
  lower : ℝ
  upper : ℝ
  aPos : 0<a
  radial : a<b
  bInside : b<R
  lowPos : 0<lower
  deep : lower<upper
  outsideHorizon : M*upper^3<1
  holdsLeaf : ∀ρ∈Icc a b,properAltitude M R ρ∈Icc lower upper

theorem ExteriorBox.radial_mem {M R : ℝ} (B : ExteriorBox M R) {ρ : ℝ} (hx : ρ∈Icc B.a B.b) : ρ∈Ioo (0:ℝ) R :=
  ⟨B.aPos.trans_le hx.1,hx.2.trans_lt B.bInside⟩

theorem ExteriorBox.exterior_mem {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) {z : ℝ} (hz : z∈Icc B.lower B.upper) :
    z∈exteriorHeight M := ⟨B.lowPos.trans_le hz.1,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (B.lowPos.le.trans hz.1) hz.2 3) hM).trans_lt B.outsideHorizon⟩

theorem horizontalFlow_d {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hx : ρ∈Ioo (0:ℝ) R) (z : ℝ) :
    HasDerivAt (fun x=>horizontalFlow M R x z)
      (-ρ*warpSlope M (properAltitude M R ρ)*leafNormalZ M R ρ*opticalDensity M z) ρ :=
  (leafNormal_radial_divergence hM hr hx).mul_const _

theorem verticalFlow_d {M R ρ z : ℝ} (Z : z∈exteriorHeight M) :
    HasDerivAt (verticalFlow M R ρ) (ρ*leafNormalZ M R ρ*(opticalDensity M z*warpSlope M z)) z :=
  (conformalWeight_d Z).const_mul _

theorem true_flow_divergence {M R ρ z : ℝ} (hM : 0≤M) (hr : 0<R) (hx : ρ∈Ioo (0:ℝ) R) (Z : z∈exteriorHeight M) :
    deriv (fun x=>horizontalFlow M R x z) ρ+deriv (verticalFlow M R ρ) z=cylinderDivergence M R ρ z := by
  rw [(horizontalFlow_d hM hr hx z).deriv,(verticalFlow_d Z).deriv]
  unfold cylinderDivergence reducedDivergence; ring

theorem cylinderDivergence_side {M R ρ z : ℝ} (hM : 0≤M) (hr : 0<R) (hx : ρ∈Ioo (0:ℝ) R) (Z : z∈exteriorHeight M) :
    (z≤properAltitude M R ρ → cylinderDivergence M R ρ z≤0) ∧
    (properAltitude M R ρ≤z → 0≤cylinderDivergence M R ρ z) := by
  have H := off_leaf_divergence_sign hM hr hx Z.1 Z.2
  constructor
  · intro l; exact mul_nonpos_of_nonneg_of_nonpos hx.1.le (le_of_not_gt (fun q=>l.not_gt (H.1.mp q)))
  · intro l; exact mul_nonneg hx.1.le (le_of_not_gt (fun q=>l.not_gt (H.2.mp q)))

theorem cylinderDivergence_cont_z {M R ρ : ℝ} :
    ContinuousOn (cylinderDivergence M R ρ) (exteriorHeight M) := by
  intro z hz
  exact continuousWithinAt_const.mul (((opticalDensity_cont z hz).mul continuousWithinAt_const).mul
    ((warpSlope_d hz.1 hz.2).continuousAt.continuousWithinAt.sub continuousWithinAt_const))

theorem flow_normalized_unit {M R ρ z : ℝ} (hM : 0≤M) (hr : 0<R) (hx : ρ∈Ioo (0:ℝ) R) (Z : z∈exteriorHeight M) :
    (horizontalFlow M R ρ z/(ρ*opticalDensity M z))^2+(verticalFlow M R ρ z/(ρ/z^2))^2=1 := by
  have eqR : horizontalFlow M R ρ z/(ρ*opticalDensity M z)=leafNormalR M R ρ := by
    unfold horizontalFlow; field_simp [hx.1.ne',(opticalDensity_pos Z.1 Z.2).ne']
  have eqZ : verticalFlow M R ρ z/(ρ/z^2)=leafNormalZ M R ρ := by
    unfold verticalFlow; field_simp [hx.1.ne',Z.1.ne']
  rw [eqR,eqZ,add_comm]; exact leaf_unit_normal hM hr hx

#print axioms true_flow_divergence
end AdS4CFT3.DiskThermal.BlackBrane
