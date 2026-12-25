import AdS4CFT3.DiskBlackBraneReferenceGaussGreen

/-!
# Shape-independent comparison for arbitrary volumetric occupancies

To compare the reference subgraph to an unknown region, no sheet count,
graph representation, genus, or connectivity is needed. Its occupancy
θ lies in [0,1] (in particular it may be a characteristic function).
The reference minimizes θ div X pointwise at every physical point of
the exterior cylinder. The excess equals |θ−χ_leaf|·|div X|, not merely
an unsigned bound. Integrability, rather than smoothness of the unknown
boundary, suffices for the resulting integrated comparison.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def leafFill (M R ρ z : ℝ) : ℝ := if z≤properAltitude M R ρ then 1 else 0

theorem reference_source_min {M R ρ z : ℝ} (hM : 0≤M) (hr : 0<R) (hx : ρ∈Ioo (0:ℝ) R) (Z : z∈exteriorHeight M) :
    leafFill M R ρ z*cylinderDivergence M R ρ z=min (cylinderDivergence M R ρ z) 0 := by
  unfold leafFill; split_ifs with e
  · rw [one_mul,min_eq_left ((cylinderDivergence_side hM hr hx Z).1 e)]
  · rw [zero_mul,min_eq_right ((cylinderDivergence_side hM hr hx Z).2 (le_of_not_ge e))]

theorem fill_defect_identity {M R ρ z θ : ℝ} (hM : 0≤M) (hr : 0<R) (hx : ρ∈Ioo (0:ℝ) R)
    (Z : z∈exteriorHeight M) (p : θ∈Icc (0:ℝ) 1) :
    θ*cylinderDivergence M R ρ z-min (cylinderDivergence M R ρ z) 0 =
      |θ-leafFill M R ρ z| * |cylinderDivergence M R ρ z| := by
  unfold leafFill; split_ifs with e
  · have L := (cylinderDivergence_side hM hr hx Z).1 e
    rw [min_eq_left L,abs_of_nonpos (sub_nonpos.mpr p.2),abs_of_nonpos L]; ring
  · have G := (cylinderDivergence_side hM hr hx Z).2 (le_of_not_ge e)
    rw [min_eq_right G,sub_zero,sub_zero,abs_of_nonneg p.1,abs_of_nonneg G]

theorem min_source_column {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {ρ : ℝ} (hx : ρ∈Icc B.a B.b) :
    (∫z in B.lower..B.upper,min (cylinderDivergence M R ρ z) 0)=referenceColumn M R B.lower ρ := by
  let h := properAltitude M R ρ
  have H := B.holdsLeaf ρ hx
  have S := B.radial_mem hx
  have C : ContinuousOn (fun z=>min (cylinderDivergence M R ρ z) 0) (Icc B.lower B.upper) :=
    continuous_min.comp_continuousOn (((cylinderDivergence_cont_z (R:=R) (ρ:=ρ)).mono (fun _ hz=>B.exterior_mem hM hz)).prodMk continuousOn_const)
  have I : IntervalIntegrable (fun z=>min (cylinderDivergence M R ρ z) 0) volume B.lower h := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le H.1]; exact C.mono (Icc_subset_Icc_right H.2)
  have J : IntervalIntegrable (fun z=>min (cylinderDivergence M R ρ z) 0) volume h B.upper := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le H.2]; exact C.mono (Icc_subset_Icc_left H.1)
  rw [←intervalIntegral.integral_add_adjacent_intervals I J]
  have U : (∫z in B.lower..h,min (cylinderDivergence M R ρ z) 0)=referenceColumn M R B.lower ρ := by
    apply intervalIntegral.integral_congr; intro z hz; rw [uIcc_of_le H.1] at hz
    exact min_eq_left ((cylinderDivergence_side hM hr S (B.exterior_mem hM ⟨hz.1,hz.2.trans H.2⟩)).1 hz.2)
  have V : (∫z in h..B.upper,min (cylinderDivergence M R ρ z) 0)=∫_ in h..B.upper,(0:ℝ) := by
    apply intervalIntegral.integral_congr; intro z hz; rw [uIcc_of_le H.2] at hz
    exact min_eq_right ((cylinderDivergence_side hM hr S (B.exterior_mem hM ⟨H.1.trans hz.1,hz.2⟩)).2 hz.1)
  rw [U,V,intervalIntegral.integral_zero,add_zero]

def fillColumn {M R : ℝ} (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ) (ρ : ℝ) :=
  ∫z in B.lower..B.upper,θ ρ z*cylinderDivergence M R ρ z

def defectColumn {M R : ℝ} (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ) (ρ : ℝ) :=
  ∫z in B.lower..B.upper,|θ ρ z-leafFill M R ρ z| * |cylinderDivergence M R ρ z|

structure SliceOccupation {M R : ℝ} (B : ExteriorBox M R) (θ : ℝ→ℝ→ℝ) : Prop where
  bound : ∀ρ∈Icc B.a B.b,∀z∈Icc B.lower B.upper,θ ρ z∈Icc 0 1
  sliceFinite : ∀ρ∈Icc B.a B.b,IntervalIntegrable (fun z=>θ ρ z*cylinderDivergence M R ρ z) volume B.lower B.upper
  radialFinite : IntervalIntegrable (fillColumn B θ) volume B.a B.b

theorem difference_columns {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ}
    (S : SliceOccupation B θ) {ρ : ℝ} (hx : ρ∈Icc B.a B.b) :
    fillColumn B θ ρ-referenceColumn M R B.lower ρ=defectColumn B θ ρ := by
  rw [←min_source_column B hM hr hx]
  have J : IntervalIntegrable (fun z=>min (cylinderDivergence M R ρ z) 0) volume B.lower B.upper := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le B.deep.le]
    exact continuous_min.comp_continuousOn (((cylinderDivergence_cont_z (R:=R) (ρ:=ρ)).mono (fun _ hz=>B.exterior_mem hM hz)).prodMk continuousOn_const)
  unfold fillColumn defectColumn; rw [←intervalIntegral.integral_sub (S.sliceFinite ρ hx) J]
  apply intervalIntegral.integral_congr
  intro z hz; rw [uIcc_of_le B.deep.le] at hz
  exact fill_defect_identity hM hr (B.radial_mem hx) (B.exterior_mem hM hz) (S.bound ρ hx z hz)

theorem mask_flux_excess {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ} (S : SliceOccupation B θ) :
    (∫ρ in B.a..B.b,fillColumn B θ ρ)-cylinderWallFlux B (horizontalFlow M R) (verticalFlow M R)=
      leafAnnulusRayArea M R B.a B.b+(∫ρ in B.a..B.b,defectColumn B θ ρ) := by
  have L := B.exterior_mem hM (show B.lower∈Icc B.lower B.upper from ⟨le_rfl,B.deep.le⟩)
  have I : IntervalIntegrable (referenceColumn M R B.lower) volume B.a B.b := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le B.radial.le]
    exact (referenceColumn_cont hM hr L).mono (fun _ hx=>B.radial_mem hx)
  have E := intervalIntegral.integral_congr (μ:=volume) (a:=B.a) (b:=B.b) (fun x hx=>difference_columns B hM hr S (by rwa [uIcc_of_le B.radial.le] at hx))
  rw [intervalIntegral.integral_sub S.radialFinite I] at E
  have Q := true_reference_flux B hM hr
  linarith only [E,Q]

theorem mask_flux_lower_bound {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) {θ : ℝ→ℝ→ℝ} (S : SliceOccupation B θ) :
    leafAnnulusRayArea M R B.a B.b≤(∫ρ in B.a..B.b,fillColumn B θ ρ)-cylinderWallFlux B (horizontalFlow M R) (verticalFlow M R) := by
  rw [mask_flux_excess B hM hr S]
  apply le_add_of_nonneg_right (intervalIntegral.integral_nonneg B.radial.le ?_)
  exact fun _ _=>intervalIntegral.integral_nonneg B.deep.le (fun _ _=>mul_nonneg (abs_nonneg _) (abs_nonneg _))

#print axioms mask_flux_excess
end AdS4CFT3.DiskThermal.BlackBrane
