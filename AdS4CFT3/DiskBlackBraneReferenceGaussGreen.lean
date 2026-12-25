import AdS4CFT3.DiskBlackBraneCylinderFlow

/-!
# Exact Gauss–Green trace identity on the *known smooth* RT subgraph

The flux through the four edges of a meridional cylinder is evaluated
by one-dimensional FTC; no divergence theorem for unknown competitors
is postulated. On the actual leaf the remaining interior flux is exactly
the induced RT area. This fixes the boundary term of a local dual perimeter.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def columnAntideriv (M R l ρ z : ℝ) :=
  ρ*leafNormalZ M R ρ*(1/z^2-1/l^2-warpSlope M (properAltitude M R ρ)*opticalHeight M l z)
def sidePotential (M R l ρ : ℝ) := ρ*leafNormalR M R ρ*opticalHeight M l (properAltitude M R ρ)
def sideRate (M R l ρ : ℝ) :=
  let h := properAltitude M R ρ;
  -ρ*warpSlope M h*leafNormalZ M R ρ*opticalHeight M l h+
    ρ*leafNormalR M R ρ*(opticalDensity M h*altitudeSlope M R ρ)
def referenceColumn (M R l ρ : ℝ) := ∫z in l..properAltitude M R ρ,cylinderDivergence M R ρ z

theorem columnAntideriv_d {M R l ρ z : ℝ} (hM : 0≤M) (L : l∈exteriorHeight M) (Z : z∈exteriorHeight M) :
    HasDerivAt (columnAntideriv M R l ρ) (cylinderDivergence M R ρ z) z := by
  apply ((((conformalWeight_d Z).sub_const _).fun_sub ((opticalHeight_d hM L Z).const_mul _)).const_mul _).congr_deriv
  unfold cylinderDivergence reducedDivergence; ring

theorem referenceColumn_value {M R l ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hx : ρ∈Ioo (0:ℝ) R) (L : l∈exteriorHeight M) :
    referenceColumn M R l ρ=columnAntideriv M R l ρ (properAltitude M R ρ) := by
  have H := altitude_exterior hM hr hx
  have sub := exteriorHeight_interval hM L H
  have J := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=l) (b:=properAltitude M R ρ)
    (fun z hz=>columnAntideriv_d (R:=R) (ρ:=ρ) hM L (sub hz)) ((cylinderDivergence_cont_z.mono sub).intervalIntegrable)
  simpa only [referenceColumn,columnAntideriv,opticalHeight,intervalIntegral.integral_same,sub_self,mul_zero,sub_zero] using J

theorem sidePotential_d {M R l ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hx : ρ∈Ioo (0:ℝ) R) (L : l∈exteriorHeight M) :
    HasDerivAt (sidePotential M R l) (sideRate M R l ρ) ρ :=
  (leafNormal_radial_divergence hM hr hx).fun_mul ((opticalHeight_d hM L (altitude_exterior hM hr hx)).comp ρ (properAltitude_d hM hr hx))

theorem side_is_radial_flux (M R l ρ : ℝ) :
    (∫z in l..properAltitude M R ρ,horizontalFlow M R ρ z)=sidePotential M R l ρ := by
  unfold horizontalFlow sidePotential opticalHeight; rw [intervalIntegral.integral_const_mul]

theorem sideRate_contAt {M R l ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hx : ρ∈Ioo (0:ℝ) R) (L : l∈exteriorHeight M) :
    ContinuousAt (sideRate M R l) ρ := by
  have U := properAltitude_contAt hM hr hx
  have E := altitude_exterior hM hr hx
  have K := (warpSlope_d E.1 E.2).continuousAt.comp (x:=ρ) U
  have W := (opticalHeight_d hM L E).continuousAt.comp (x:=ρ) U
  have O := (opticalDensity_cont.continuousAt ((exteriorHeight_open M).mem_nhds E)).comp (x:=ρ) U
  obtain ⟨r,z⟩ := leafNormal_contAt hM hr hx
  exact (((continuousAt_id.neg.mul K).mul z).mul W).add ((continuousAt_id.mul r).mul (O.mul (altitudeSlope_contAt hM hr hx)))

theorem exact_leaf_column {M R l ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hx : ρ∈Ioo (0:ℝ) R) (L : l∈exteriorHeight M) :
    referenceColumn M R l ρ=leafVerticalArea M R ρ+sideRate M R l ρ-verticalFlow M R ρ l := by
  rw [referenceColumn_value hM hr hx L,vertical_leaf_saturation hM hr hx]
  unfold columnAntideriv verticalFlux sideRate verticalFlow; ring

theorem referenceColumn_cont {M R l : ℝ} (hM : 0≤M) (hr : 0<R) (L : l∈exteriorHeight M) :
    ContinuousOn (referenceColumn M R l) (Ioo 0 R) := by
  have C : ContinuousOn (fun x=>leafVerticalArea M R x+sideRate M R l x-verticalFlow M R x l) (Ioo 0 R) := by
    intro x hx
    exact (((leafVerticalArea_contAt hM hr hx).add (sideRate_contAt hM hr hx L)).sub
      ((continuousAt_id.mul (leafNormal_contAt hM hr hx).2).mul continuousAt_const)).continuousWithinAt
  exact C.congr fun x hx=>exact_leaf_column hM hr hx L

def cylinderWallFlux {M R : ℝ} (B : ExteriorBox M R) (r z : ℝ→ℝ→ℝ) :=
  (∫y in B.lower..properAltitude M R B.b,r B.b y)-(∫y in B.lower..properAltitude M R B.a,r B.a y)-
  ∫x in B.a..B.b,z x B.lower

theorem true_reference_flux {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) :
    (∫x in B.a..B.b,referenceColumn M R B.lower x)-cylinderWallFlux B (horizontalFlow M R) (verticalFlow M R)=
      leafAnnulusRayArea M R B.a B.b := by
  let l := B.lower
  have L : l∈exteriorHeight M := B.exterior_mem hM ⟨le_rfl,B.deep.le⟩
  have subset : uIcc B.a B.b⊆Ioo (0:ℝ) R := by rw [uIcc_of_le B.radial.le]; exact fun _ h=>B.radial_mem h
  have I : IntervalIntegrable (leafVerticalArea M R) volume B.a B.b :=
    (show ContinuousOn _ (uIcc B.a B.b) from fun _ hx=>(leafVerticalArea_contAt hM hr (subset hx)).continuousWithinAt).intervalIntegrable
  have J : IntervalIntegrable (sideRate M R l) volume B.a B.b :=
    (show ContinuousOn _ (uIcc B.a B.b) from fun _ hx=>(sideRate_contAt hM hr (subset hx) L).continuousWithinAt).intervalIntegrable
  have K : IntervalIntegrable (fun x=>verticalFlow M R x l) volume B.a B.b :=
    (show ContinuousOn _ (uIcc B.a B.b) from fun _ hx=>((continuousAt_id.mul (leafNormal_contAt hM hr (subset hx)).2).mul continuousAt_const).continuousWithinAt).intervalIntegrable
  have G := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=B.a) (b:=B.b) (fun _ hx=>sidePotential_d hM hr (subset hx) L) J
  have Q := intervalIntegral.integral_congr (μ:=volume) (fun x hx=>exact_leaf_column hM hr (subset hx) L)
  change (∫x in B.a..B.b,referenceColumn M R l x) = ∫x in B.a..B.b,leafVerticalArea M R x+sideRate M R l x-verticalFlow M R x l at Q
  unfold cylinderWallFlux leafAnnulusRayArea
  rw [side_is_radial_flux,side_is_radial_flux]
  change (∫x in B.a..B.b,referenceColumn M R l x)-(sidePotential M R l _-sidePotential M R l _-(∫x in B.a..B.b,verticalFlow M R x l))=_
  rw [Q,intervalIntegral.integral_sub (I.add J) K,intervalIntegral.integral_add I J,G]; ring

#print axioms true_reference_flux
end AdS4CFT3.DiskThermal.BlackBrane
