import AdS4CFT3.DiskBlackBraneAttainedCurrentMinimum

/-!
# Proper volume, not just coordinate volume, controls geometric stability

The spatial metric is L² z⁻²(diag(1,ρ²,A)) on the static slice. Thus its
volume density is L³ρ√A/z³. On a compact exterior cylinder this density
has a positive explicit upper bound. Comparing actual proper wedge
volumes therefore converts coordinate stability into an invariant
statement in the physical AdS metric.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def spatialVolumeDensity (M ρ z : ℝ) := ρ*opticalStretch M z/z^3
def maxBoxJacobian {M R : ℝ} (B : ExteriorBox M R) := B.b*opticalStretch M B.upper/B.lower^3

theorem spatial_volume_determinant {M ρ z L : ℝ} (Z : z∈exteriorHeight M) :
    (L^3*spatialVolumeDensity M ρ z)^2=(L^2/z^2)*(L^2*ρ^2/z^2)*(L^2*radialMetric M z/z^2) := by
  unfold spatialVolumeDensity
  rw [mul_pow,div_pow,mul_pow,opticalStretch_sq Z.2]; ring

theorem maxBoxJacobian_pos {M R : ℝ} (B : ExteriorBox M R) : 0<maxBoxJacobian B :=
  div_pos (mul_pos (B.aPos.trans B.radial) (opticalStretch_pos B.outsideHorizon)) (pow_pos B.lowPos 3)

theorem box_jacobian_bounds {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) {ρ z : ℝ}
    (hx : ρ∈Icc B.a B.b) (hz : z∈Icc B.lower B.upper) :
    spatialVolumeDensity M ρ z∈Ioc (0:ℝ) (maxBoxJacobian B) := by
  have Z := B.exterior_mem hM hz
  have U : radialMetric M z≤radialMetric M B.upper :=
    one_div_le_one_div_of_le (sub_pos.mpr B.outsideHorizon) (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Z.1.le hz.2 3) hM) _)
  have O : opticalStretch M z≤opticalStretch M B.upper := sqrt_le_sqrt U
  have X := B.aPos.trans_le hx.1
  refine ⟨div_pos (mul_pos X (opticalStretch_pos Z.2)) (pow_pos Z.1 3),?_⟩
  exact div_le_div₀ (mul_nonneg (B.aPos.trans B.radial).le (opticalStretch_pos B.outsideHorizon).le)
    (mul_le_mul hx.2 O (opticalStretch_pos Z.2).le (B.aPos.trans B.radial).le)
    (pow_pos B.lowPos 3) (pow_le_pow_left₀ B.lowPos.le hz.1 3)

def boxTotal {M R : ℝ} (B : ExteriorBox M R) (f : SpatialPoint→ℝ) := ∫φ in 0..2*π,boxRay B f φ

theorem boxTotal_mono {M R : ℝ} (B : ExteriorBox M R) {f g : SpatialPoint→ℝ} (F : BoxIntegrable B f) (G : BoxIntegrable B g)
    (le : ∀φ∈Icc 0 (2*π),∀x∈Icc B.a B.b,∀z∈Icc B.lower B.upper,f (φ,x,z)≤g (φ,x,z)) :
    boxTotal B f≤boxTotal B g := by
  apply intervalIntegral.integral_mono_on (show (0:ℝ)≤2*π by positivity) F.angular G.angular
  intro φ hφ; apply intervalIntegral.integral_mono_on B.radial.le (F.ray φ hφ) (G.ray φ hφ)
  intro x hx; exact intervalIntegral.integral_mono_on B.deep.le (F.column φ hφ x hx) (G.column φ hφ x hx) (le φ hφ x hx)

theorem boxTotal_scale {M R : ℝ} (B : ExteriorBox M R) (f : SpatialPoint→ℝ) (k : ℝ) :
    boxTotal B (fun p=>k*f p)=k*boxTotal B f := by
  simp only [boxTotal,boxRay,boxColumn,intervalIntegral.integral_const_mul]

theorem BoxIntegrable.scale {M R : ℝ} {B : ExteriorBox M R} {f : SpatialPoint→ℝ} (F : BoxIntegrable B f) (k : ℝ) :
    BoxIntegrable B (fun p=>k*f p) := by
  constructor
  · exact fun φ hφ x hx=>(F.column φ hφ x hx).const_mul k
  · intro φ hφ; change IntervalIntegrable (fun x=>∫z in B.lower..B.upper,k*f (φ,x,z)) volume B.a B.b
    simpa only [boxColumn,intervalIntegral.integral_const_mul] using (F.ray φ hφ).const_mul k
  · change IntervalIntegrable (fun φ=>∫x in B.a..B.b,∫z in B.lower..B.upper,k*f (φ,x,z)) volume 0 (2*π)
    simpa only [boxRay,boxColumn,intervalIntegral.integral_const_mul] using F.angular.const_mul k

def physicalMismatchKernel (M R : ℝ) (θ : ℝ→ℝ→ℝ→ℝ) (p : SpatialPoint) :=
  layerMismatch M R (θ p.1) p.2.1 p.2.2*spatialVolumeDensity M p.2.1 p.2.2
def properMismatchVolume {M R : ℝ} (B : ExteriorBox M R) (L : ℝ) (θ : ℝ→ℝ→ℝ→ℝ) :=
  L^3*boxTotal B (physicalMismatchKernel M R θ)

theorem properMismatch_integrable {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R)
    {θ : ℝ→ℝ→ℝ→ℝ} (S : BorelOccupation B θ) : BoxIntegrable B (physicalMismatchKernel M R θ) := by
  have W : Measurable (fun p:SpatialPoint=>leafFill M R p.2.1 p.2.2) := (reference_borel B hM hr).measurable
  have G : Measurable (physicalMismatchKernel M R θ) := by
    apply (continuous_abs.measurable.comp (S.measurable.sub W)).mul
    unfold spatialVolumeDensity opticalStretch radialMetric; fun_prop
  apply box_borel_integrable B G (K:=maxBoxJacobian B)
  intro φ hφ x hx z hz
  have D := box_jacobian_bounds B hM hx hz
  have K := layerMismatch_bound (M:=M) (R:=R) (S.bounds φ hφ x hx z hz)
  change |layerMismatch M R (θ φ) x z*spatialVolumeDensity M x z|≤_
  rw [abs_of_nonneg (mul_nonneg K.1 D.1.le)]
  exact (mul_le_mul_of_nonneg_right K.2 D.1.le).trans (by simpa only [one_mul] using D.2)

theorem proper_volume_comparison {M R L : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) (hL : 0<L)
    {θ : ℝ→ℝ→ℝ→ℝ} (S : BorelOccupation B θ) :
    0≤properMismatchVolume B L θ ∧ properMismatchVolume B L θ≤(L^3*maxBoxJacobian B)*bulkMismatchMass B θ := by
  let f (p : SpatialPoint) := layerMismatch M R (θ p.1) p.2.1 p.2.2
  let g := physicalMismatchKernel M R θ
  have F0 := S.finiteMismatch hM hr
  have F : BoxIntegrable B f := ⟨F0.depth,F0.radial,F0.angular⟩
  have G := properMismatch_integrable B hM hr S
  have c := boxTotal_mono B G (F.scale (maxBoxJacobian B)) (fun φ hφ x hx z hz=>by
    change _*spatialVolumeDensity M x z≤maxBoxJacobian B*f (φ,x,z)
    rw [mul_comm (maxBoxJacobian B)]
    exact mul_le_mul_of_nonneg_left (box_jacobian_bounds B hM hx hz).2 (abs_nonneg _))
  rw [boxTotal_scale] at c
  have pos : 0≤boxTotal B g := by
    apply intervalIntegral.integral_nonneg (show (0:ℝ)≤2*π by positivity); intro φ hφ
    apply intervalIntegral.integral_nonneg B.radial.le; intro x hx
    exact intervalIntegral.integral_nonneg B.deep.le (fun z hz=>mul_nonneg (abs_nonneg _) (box_jacobian_bounds B hM hx hz).1.le)
  exact ⟨mul_nonneg (pow_nonneg hL.le 3) pos,
    (mul_le_mul_of_nonneg_left c (pow_nonneg hL.le 3)).trans_eq (mul_assoc _ _ _).symm⟩

#print axioms proper_volume_comparison
end AdS4CFT3.DiskThermal.BlackBrane
