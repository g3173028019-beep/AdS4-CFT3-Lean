import AdS4CFT3.DiskBlackBraneLeafNormal
import AdS4CFT3.DiskBlackBraneOpticalHeightGap

/-!
# Quantitative support for RT patches over the boundary plane

The competitor has an arbitrary radial derivative and arbitrary angular
derivative. It is not expressed as a graph in the polar ray angle. After
subtracting a single exact meridional derivative, its area excess controls
a strictly positive optical-height mismatch to the true thermal leaf.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def altitudeSlope (M R ρ : ℝ) := (transverseSlope M R (properAltitude M R ρ))⁻¹
def verticalAreaDensity (M ρ z p q : ℝ) := ρ*orientedPatchArea M z 1 (-p) (-q/ρ)
def leafVerticalArea (M R ρ : ℝ) := verticalAreaDensity M ρ (properAltitude M R ρ) (altitudeSlope M R ρ) 0
def verticalFlux (M R ρ z p : ℝ) := ρ*(leafNormalZ M R ρ/z^2-leafNormalR M R ρ*opticalDensity M z*p)

theorem vertical_comass {M R ρ z : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R)
    (ext : M*z^3<1) (p q : ℝ) : verticalFlux M R ρ z p≤verticalAreaDensity M ρ z p q := by
  have F := (le_abs_self _).trans (unit_flux_comass ext (leaf_unit_normal hM hr hρ) 1 (-p) (-q/ρ))
  apply le_trans ?_ (mul_le_mul_of_nonneg_left F hρ.1.le)
  unfold verticalFlux orientedPatchFlux opticalDensity; exact le_of_eq (by ring)

theorem upward_saturation {M z s : ℝ} (ext : M*z^3<1) (sn : s<0) :
    orientedPatchArea M z 1 (-(s⁻¹)) 0=orientedPatchFlux M z (normalZ M z s) (normalR M z s) 1 (-(s⁻¹)) := by
  let Q := depthRoot M z s
  let B := opticalStretch M z
  have qp : 0<Q := depthRoot_pos ext s
  have sq : Q^2=radialMetric M z+s^2 := depthRoot_square ext s
  have bq : B^2=radialMetric M z := opticalStretch_sq ext
  have S : 0≤-(Q/s) := neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos qp.le sn.le)
  have F : 1^2+radialMetric M z*((-s⁻¹)^2+0^2)=(-(Q/s))^2 := by
    field_simp [sn.ne]; linarith only [sq]
  unfold orientedPatchArea orientedPatchFlux; rw [F,sqrt_sq S]
  congr 1
  change -(Q/s)= -s/Q*1+B/Q*B*(-s⁻¹)
  field_simp [qp.ne',sn.ne]; linarith only [sq,bq]

theorem vertical_leaf_saturation {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R) :
    leafVerticalArea M R ρ=verticalFlux M R ρ (properAltitude M R ρ) (altitudeSlope M R ρ) := by
  have H := properAltitude_inside hM hr hρ
  have E := depth_branch_exterior hM hr (Ioo_subset_Ioc_self H)
  unfold leafVerticalArea verticalAreaDensity altitudeSlope
  rw [neg_zero,zero_div,upward_saturation E (transverseSlope_neg hM hr H)]
  unfold verticalFlux leafNormalR leafNormalZ orientedPatchFlux opticalDensity; ring

def heightWork (M R l : ℝ) (v : ℝ→ℝ) (ρ : ℝ) :=
  ρ*leafNormalR M R ρ*(opticalHeight M l (v ρ)-opticalHeight M l (properAltitude M R ρ))

def heightWorkRate (M R l ρ z p : ℝ) :=
  let h := properAltitude M R ρ;
  -ρ*warpSlope M h*leafNormalZ M R ρ*(opticalHeight M l z-opticalHeight M l h)+
  ρ*leafNormalR M R ρ*(opticalDensity M z*p-opticalDensity M h*altitudeSlope M R ρ)

theorem heightWork_d {M R l ρ p : ℝ} {v : ℝ→ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R)
    (L : l∈exteriorHeight M) (Z : v ρ∈exteriorHeight M) (D : HasDerivAt v p ρ) :
    HasDerivAt (heightWork M R l v) (heightWorkRate M R l ρ (v ρ) p) ρ := by
  have H := properAltitude_inside hM hr hρ
  have E : properAltitude M R ρ∈exteriorHeight M := ⟨H.1,depth_branch_exterior hM hr (Ioo_subset_Ioc_self H)⟩
  exact (leafNormal_radial_divergence hM hr hρ).fun_mul
    (((opticalHeight_d hM L Z).comp ρ D).fun_sub ((opticalHeight_d hM L E).comp ρ (properAltitude_d hM hr hρ)))

theorem vertical_optical_support {M R l ρ z : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R)
    (Z : z∈exteriorHeight M) (p q : ℝ) :
    ρ*leafNormalZ M R ρ*heightRemainder M l (properAltitude M R ρ) z ≤
      verticalAreaDensity M ρ z p q-leafVerticalArea M R ρ+heightWorkRate M R l ρ z p := by
  rw [vertical_leaf_saturation hM hr hρ]
  have C := vertical_comass hM hr hρ Z.2 p q
  have I : ρ*leafNormalZ M R ρ*heightRemainder M l (properAltitude M R ρ) z =
      verticalFlux M R ρ z p-verticalFlux M R ρ (properAltitude M R ρ) (altitudeSlope M R ρ)+
      heightWorkRate M R l ρ z p := by unfold heightRemainder verticalFlux heightWorkRate; ring
  linarith only [I,C]

#print axioms vertical_optical_support
end AdS4CFT3.DiskThermal.BlackBrane
