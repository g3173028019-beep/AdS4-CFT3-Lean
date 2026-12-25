import AdS4CFT3.DiskBlackBraneCylinderEuler

/-!
# A convex optical-height warp and a unit-comass flux for the thermal disk

In the time-symmetric spatial metric z⁻²(dx²+dy²+A dz²) set B=√A.
Optical height has differential B dz/z²; the conformal area weight
g=1/z² has derivative κ=−2/(zB) with respect to optical height.
Its *second* optical derivative is exactly 2+Mz³. Convexity of this
warp, special to the planar AdS₄ black-brane coefficients here, gives
the required sign of the off-shell subcalibrating divergence.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

def opticalStretch (M z : ℝ) := sqrt (radialMetric M z)
def opticalDensity (M z : ℝ) := opticalStretch M z/z^2
def warpSlope (M z : ℝ) := -2/(z*opticalStretch M z)

theorem opticalStretch_pos {M z : ℝ} (ext : M*z^3<1) : 0<opticalStretch M z := sqrt_pos.mpr (radialMetric_pos ext)
theorem opticalStretch_sq {M z : ℝ} (ext : M*z^3<1) : (opticalStretch M z)^2=radialMetric M z := sq_sqrt (radialMetric_pos ext).le
theorem opticalStretch_d {M z : ℝ} (ext : M*z^3<1) :
    HasDerivAt (opticalStretch M) (radialMetricPrime M z/(2*opticalStretch M z)) z :=
  (radialMetric_d ext).sqrt (radialMetric_pos ext).ne'

theorem warpSlope_d {M z : ℝ} (hz : 0<z) (ext : M*z^3<1) :
    HasDerivAt (warpSlope M) (opticalDensity M z*(2+M*z^3)) z := by
  let B := opticalStretch M z
  have bp : 0<B := opticalStretch_pos ext
  have Q := (hasDerivAt_const z (-2:ℝ)).fun_div ((hasDerivAt_id' z).fun_mul (opticalStretch_d ext)) (mul_pos hz bp).ne'
  apply Q.congr_deriv
  have B2 : B^2=1/(1-M*z^3) := opticalStretch_sq ext
  have p : 1-M*z^3≠0 := (sub_pos.mpr ext).ne'
  have B4 : B^4=1/(1-M*z^3)^2 := by rw [show B^4=(B^2)^2 by ring,B2,div_pow,one_pow]
  change (0*(z*B)- -2*(1*B+z*(radialMetricPrime M z/(2*B))))/(z*B)^2=(B/z^2)*(2+M*z^3)
  field_simp [hz.ne',bp.ne']; unfold radialMetricPrime
  rw [B4,B2]; field_simp [p] <;> ring

theorem opticalDensity_pos {M z : ℝ} (hz : 0<z) (ext : M*z^3<1) : 0<opticalDensity M z :=
  div_pos (opticalStretch_pos ext) (sq_pos_of_pos hz)

theorem warpSlope_lt {M x y : ℝ} (hM : 0≤M) (hx : 0<x) (xy : x<y) (ey : M*y^3<1) :
    warpSlope M x<warpSlope M y := by
  have H (z : ℝ) (hz : z∈Icc x y) : M*z^3<1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx.le.trans hz.1) hz.2 3) hM).trans_lt ey
  apply strictMonoOn_of_deriv_pos (convex_Icc x y)
    (fun z hz=>(warpSlope_d (hx.trans_le hz.1) (H z hz)).continuousAt.continuousWithinAt) ?_
    (show x∈Icc x y from ⟨le_rfl,xy.le⟩) (show y∈Icc x y from ⟨xy.le,le_rfl⟩) xy
  intro z hz; rw [interior_Icc] at hz
  have P := hx.trans hz.1
  have E := H z (Ioo_subset_Icc_self hz)
  rw [(warpSlope_d P E).deriv]
  exact mul_pos (opticalDensity_pos P E) (by positivity)

def orientedPatchArea (M z jZ jR jΦ : ℝ) := sqrt (jZ^2+radialMetric M z*(jR^2+jΦ^2))/z^2
def orientedPatchFlux (M z nZ nR jZ jR : ℝ) := (nZ*jZ+nR*opticalStretch M z*jR)/z^2

theorem unit_flux_comass {M z a b : ℝ} (ext : M*z^3<1) (unit : a^2+b^2=1) (jZ jR jΦ : ℝ) :
    |orientedPatchFlux M z a b jZ jR|≤orientedPatchArea M z jZ jR jΦ := by
  unfold orientedPatchFlux orientedPatchArea; rw [abs_div,abs_of_nonneg (sq_nonneg z)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg z)
  have id : (a*jZ+b*opticalStretch M z*jR)^2+(b*jZ-a*opticalStretch M z*jR)^2 =
      jZ^2+radialMetric M z*jR^2 := by
    rw [←opticalStretch_sq ext]
    linear_combination (jZ^2+(opticalStretch M z)^2*jR^2)*unit
  have pos := mul_nonneg (radialMetric_pos ext).le (sq_nonneg jΦ)
  apply (Real.le_sqrt (abs_nonneg _) (add_nonneg (sq_nonneg _) (mul_nonneg (radialMetric_pos ext).le (add_nonneg (sq_nonneg _) (sq_nonneg _))))).mpr
  rw [sq_abs]
  nlinarith only [id,sq_nonneg (b*jZ-a*opticalStretch M z*jR),pos]

#print axioms warpSlope_d
#print axioms unit_flux_comass
end AdS4CFT3.DiskThermal.BlackBrane
