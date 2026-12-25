import AdS4CFT3.DiskBlackBraneDisplacementMoment

/-!
# One-column quantitative stability without sheet topology

The occupancy distance from the actual entanglement wedge is the integral
of |θ−χ_leaf| through a vertical column. The calibrated source error bounds
its square. The linearized-in-mass form is designed for integrating over
the whole annulus using only L¹ regularity, with no L² premise on θ.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def layerMismatch (M R : ℝ) (θ : ℝ→ℝ→ℝ) (ρ z : ℝ) := |θ ρ z-leafFill M R ρ z|
def layerMass {M R : ℝ} (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ) (ρ : ℝ) :=
  ∫z in B.lower..B.upper,layerMismatch M R θ ρ z

theorem layerMismatch_bound {M R ρ z : ℝ} {θ : ℝ→ℝ→ℝ} (p : θ ρ z∈Icc (0:ℝ) 1) :
    layerMismatch M R θ ρ z∈Icc (0:ℝ) 1 := by
  refine ⟨abs_nonneg _,?_⟩
  unfold layerMismatch leafFill; split_ifs
  · rw [abs_of_nonpos (sub_nonpos.mpr p.2)]; linarith only [p.1]
  · rw [sub_zero,abs_of_nonneg p.1]; exact p.2

theorem layer_quadratic_defect {M R ν : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) (hp : 0<ν)
    (floor : ∀x∈Icc B.a B.b,ν≤leafNormalZ M R x) {θ : ℝ→ℝ→ℝ} (S : SliceOccupation B θ)
    {ρ : ℝ} (hx : ρ∈Icc B.a B.b) (mass : IntervalIntegrable (layerMismatch M R θ ρ) volume B.lower B.upper) :
    boxStiffness B ν*((layerMass B θ ρ)^2/4)≤defectColumn B θ ρ := by
  let h := properAltitude M R ρ
  let η := layerMismatch M R θ ρ
  let C := boxStiffness B ν
  have aC : 0≤C := (boxStiffness_pos B hp).le
  have P (z : ℝ) (hz : z∈Icc B.lower B.upper) : η z∈Icc (0:ℝ) 1 := layerMismatch_bound (S.bound ρ hx z hz)
  have W : Continuous (fun z:ℝ=>|z-h|) := (continuous_id.sub continuous_const).abs
  have I : IntervalIntegrable (fun z=>η z*|z-h|) volume B.lower B.upper := mass.mul_continuousOn W.continuousOn
  have J : IntervalIntegrable (fun z=>η z*|cylinderDivergence M R ρ z|) volume B.lower B.upper := by
    apply mass.mul_continuousOn; rw [uIcc_of_le B.deep.le]
    exact (cylinderDivergence_cont_z.mono (fun _ hz=>B.exterior_mem hM hz)).abs
  have K := intervalIntegral.integral_mono_on B.deep.le (I.const_mul C) J (fun z hz=>by
    have Q := mul_le_mul_of_nonneg_left (true_flow_stiffness B hM hr hp floor hx hz) (P z hz).1
    change C*(η z*|z-h|)≤η z*|cylinderDivergence M R ρ z|
    change η z*(C*|z-h|)≤_ at Q; linarith only [Q])
  change (∫z in B.lower..B.upper,C*(η z*|z-h|))≤_ at K
  rw [intervalIntegral.integral_const_mul] at K
  exact (mul_le_mul_of_nonneg_left (bounded_occupation_moment B.deep.le P mass I) aC).trans K

theorem layer_affine_defect {M R ν : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) (hp : 0<ν)
    (floor : ∀x∈Icc B.a B.b,ν≤leafNormalZ M R x) {θ : ℝ→ℝ→ℝ} (S : SliceOccupation B θ)
    {ρ : ℝ} (hx : ρ∈Icc B.a B.b) (mass : IntervalIntegrable (layerMismatch M R θ ρ) volume B.lower B.upper) (k : ℝ) :
    boxStiffness B ν*(k*layerMass B θ ρ-k^2)≤defectColumn B θ ρ := by
  have Q := layer_quadratic_defect B hM hr hp floor S hx mass
  apply le_trans _ Q
  apply mul_le_mul_of_nonneg_left _ (boxStiffness_pos B hp).le
  nlinarith only [sq_nonneg (layerMass B θ ρ/2-k)]

theorem defect_column_integrable {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ} (S : SliceOccupation B θ) :
    IntervalIntegrable (defectColumn B θ) volume B.a B.b := by
  have L := B.exterior_mem hM (show B.lower∈Icc B.lower B.upper from ⟨le_rfl,B.deep.le⟩)
  have I : IntervalIntegrable (referenceColumn M R B.lower) volume B.a B.b := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le B.radial.le]
    exact (referenceColumn_cont hM hr L).mono (fun _ hx=>B.radial_mem hx)
  apply (S.radialFinite.sub I).congr
  intro x hx; rw [uIoc_of_le B.radial.le] at hx
  exact difference_columns B hM hr S (Ioc_subset_Icc_self hx)

theorem defect_total_integrable {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ→ℝ}
    (S : CylinderOccupation B θ) :
    IntervalIntegrable (fun φ=>∫ρ in B.a..B.b,defectColumn B (θ φ) ρ) volume 0 (2*π) := by
  apply ((trueProbe_integrable B hM hr S).total.sub (intervalIntegrable_const (b:=2*π) (c:=leafAnnulusRayArea M R B.a B.b))).congr
  intro φ hx; rw [uIoc_of_le (show (0:ℝ)≤2*π by positivity)] at hx
  have Q := mask_flux_excess B hM hr (S.slices φ (Ioc_subset_Icc_self hx))
  change (trueProbe M R).rayScore B θ φ-_=_
  rw [trueProbe_score_slice B hM hr]; linarith only [Q]

#print axioms layer_quadratic_defect
end AdS4CFT3.DiskThermal.BlackBrane
