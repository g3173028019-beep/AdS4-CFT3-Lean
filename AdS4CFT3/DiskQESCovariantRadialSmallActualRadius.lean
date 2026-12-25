import AdS4CFT3.DiskQESCovariantRadialSmallSmoothTimeGraph
import AdS4CFT3.DiskQESCovariantRadialSolidBoundary

/-! # Actual finite cap radius as a function of true Poincaré depth

Using the true global inverse depth, reparameterize the spatial
projection of the coupled radial solution as a single-valued
radius over the literal finite physical z interval. Its actual
base radius is exp(u), its interior radius remains positive
and its tip radius is exactly zero. Continuity includes the
rim and axis; no artificial boundary at a nonzero cutoff
or a second cap face is introduced.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def SmallActualCovariantRadialSolution.axisHeight {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):ℝ:=exp u*S.dimensionlessDepth 1

def SmallActualCovariantRadialSolution.scaledDepthInverse {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u z : ℝ):ℝ:=S.globalDepthIso.symm (z/exp u)

def SmallActualCovariantRadialSolution.capRadiusAtDepth {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u z : ℝ):ℝ:=
  rho (S.scaledDepthInverse u z) (u+S.height (S.scaledDepthInverse u z))

theorem SmallActualCovariantRadialSolution.axis_height_pos {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):0<S.axisHeight u :=
  mul_pos (exp_pos _) S.depth_endpoints.2

theorem SmallActualCovariantRadialSolution.scaled_depth_inverse_actual {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    S.scaledDepthInverse u (exp u*S.dimensionlessDepth t)=t := by
  unfold SmallActualCovariantRadialSolution.scaledDepthInverse
  rw [show exp u*S.dimensionlessDepth t/exp u=S.dimensionlessDepth t by field_simp [(exp_pos u).ne'],
    ←S.global_depth_physical_eq T,←S.global_depth_iso_apply t]
  exact S.globalDepthIso.symm_apply_apply t

theorem SmallActualCovariantRadialSolution.scaled_depth_inverse_zero {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):S.scaledDepthInverse u 0=0 := by
  have E:exp u*S.dimensionlessDepth 0=0:=by rw [S.depth_endpoints.1,mul_zero]
  simpa only [E] using S.scaled_depth_inverse_actual u (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)

theorem SmallActualCovariantRadialSolution.scaled_depth_inverse_axis {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):S.scaledDepthInverse u (S.axisHeight u)=1 :=
  S.scaled_depth_inverse_actual u ⟨zero_le_one,le_rfl⟩

theorem SmallActualCovariantRadialSolution.scaled_depth_inverse_strict_mono {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):StrictMono (S.scaledDepthInverse u) := by
  intro z w Z
  exact S.globalDepthIso.symm.strictMono (div_lt_div_of_pos_right Z (exp_pos u))

theorem SmallActualCovariantRadialSolution.scaled_depth_inverse_range {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {z : ℝ} (Z : z∈Icc (0:ℝ) (S.axisHeight u)):
    S.scaledDepthInverse u z∈Icc (0:ℝ) 1 := by
  have M:Monotone (S.scaledDepthInverse u):=(S.scaled_depth_inverse_strict_mono u).monotone
  obtain ⟨A,B⟩:=Z
  have E:=M A
  have F:=M B
  rw [S.scaled_depth_inverse_zero u] at E
  rw [S.scaled_depth_inverse_axis u] at F
  exact ⟨E,F⟩

theorem SmallActualCovariantRadialSolution.scaled_depth_inverse_interior {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {z : ℝ} (Z : z∈Ioo (0:ℝ) (S.axisHeight u)):
    S.scaledDepthInverse u z∈Ioo (0:ℝ) 1 := by
  have M:=S.scaled_depth_inverse_strict_mono u
  have E:=M Z.1
  have F:=M Z.2
  rw [S.scaled_depth_inverse_zero u] at E
  rw [S.scaled_depth_inverse_axis u] at F
  exact ⟨E,F⟩

theorem SmallActualCovariantRadialSolution.cap_radius_continuous {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):Continuous (S.capRadiusAtDepth u) := by
  have C:Continuous (S.scaledDepthInverse u):=S.globalDepthIso.symm.continuous.comp (continuous_id.div_const _)
  have H:Continuous S.height:=radial_closed_height_extension_continuous _
  unfold SmallActualCovariantRadialSolution.capRadiusAtDepth rho ang
  exact (Real.continuous_exp.comp (continuous_const.add (H.comp C))).mul
    (continuous_sqrt.comp (continuous_const.sub (C.pow 2)))

theorem SmallActualCovariantRadialSolution.cap_radius_nonnegative {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u z : ℝ):0≤S.capRadiusAtDepth u z := by
  unfold SmallActualCovariantRadialSolution.capRadiusAtDepth rho
  positivity

theorem SmallActualCovariantRadialSolution.cap_radius_positive {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {z : ℝ} (Z : z∈Ioo (0:ℝ) (S.axisHeight u)):
    0<S.capRadiusAtDepth u z := by
  unfold SmallActualCovariantRadialSolution.capRadiusAtDepth rho
  exact mul_pos (exp_pos _) (sqrt_pos.mpr (ang_pos (S.scaled_depth_inverse_interior u Z)))

theorem SmallActualCovariantRadialSolution.cap_radius_base {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    S.capRadiusAtDepth u 0=exp u := by
  unfold SmallActualCovariantRadialSolution.capRadiusAtDepth rho
  rw [S.scaled_depth_inverse_zero u,S.anchored.1]
  norm_num [ang]

theorem SmallActualCovariantRadialSolution.cap_radius_tip {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    S.capRadiusAtDepth u (S.axisHeight u)=0 := by
  unfold SmallActualCovariantRadialSolution.capRadiusAtDepth rho
  rw [S.scaled_depth_inverse_axis u]
  norm_num [ang]

theorem SmallActualCovariantRadialSolution.cap_radius_actual_depth {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    S.capRadiusAtDepth u (exp u*S.dimensionlessDepth t)=rho t (u+S.height t) := by
  unfold SmallActualCovariantRadialSolution.capRadiusAtDepth
  rw [S.scaled_depth_inverse_actual u T]

theorem SmallActualCovariantRadialSolution.scaled_depth_at_range {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {z : ℝ} (Z : z∈Icc (0:ℝ) (S.axisHeight u)):
    exp u*S.dimensionlessDepth (S.scaledDepthInverse u z)=z := by
  have T:=S.scaled_depth_inverse_range u Z
  rw [←S.global_depth_physical_eq T,←S.global_depth_iso_apply]
  unfold SmallActualCovariantRadialSolution.scaledDepthInverse
  rw [S.globalDepthIso.apply_symm_apply]
  field_simp [(exp_pos u).ne']

theorem SmallActualCovariantRadialSolution.actual_spatial_depth {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u t φ : ℝ):
    (S.actualEvent u t φ).spatial.z=exp u*S.dimensionlessDepth t := by
  unfold SmallActualCovariantRadialSolution.actualEvent centerEvent polarPoint cylindricalPoint
    SmallActualCovariantRadialSolution.dimensionlessDepth depth
  rw [exp_add];ring

theorem SmallActualCovariantRadialSolution.actual_cap_radius_sq {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u t φ : ℝ):
    (S.actualEvent u t φ).spatial.x^2+(S.actualEvent u t φ).spatial.y^2=rho t (u+S.height t)^2 := by
  unfold SmallActualCovariantRadialSolution.actualEvent centerEvent polarPoint cylindricalPoint
  dsimp
  nlinarith only [congrArg (fun z=>rho t (u+S.height t)^2*z) (Real.sin_sq_add_cos_sq φ)]

#print axioms SmallActualCovariantRadialSolution.cap_radius_continuous
#print axioms SmallActualCovariantRadialSolution.scaled_depth_at_range
end AdS4CFT3.DiskQES.Covariant
