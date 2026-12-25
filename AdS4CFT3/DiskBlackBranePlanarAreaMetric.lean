import AdS4CFT3.DiskBlackBraneVerticalAnnulus

/-!
# Induced metric and least area for nonaxisymmetric graphs over a plane annulus

The planar-graph area is the determinant of the pullback of the actual
static black-brane spatial metric; in particular the angular derivative
has the polar-coordinate weight ρ⁻². Equality in the total two-dimensional
comparison fixes the height on every ray, not merely almost everywhere.
No polar star-graph assumption is made.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def planeMetricRR (M z p : ℝ) := (1+radialMetric M z*p^2)/z^2
def planeMetricRF (M z p q : ℝ) := radialMetric M z*p*q/z^2
def planeMetricFF (M ρ z q : ℝ) := (ρ^2+radialMetric M z*q^2)/z^2

theorem plane_induced_determinant {M ρ z : ℝ} (hp : 0<ρ) (Z : z∈exteriorHeight M) (p q : ℝ) :
    planeMetricRR M z p*planeMetricFF M ρ z q-(planeMetricRF M z p q)^2=(verticalAreaDensity M ρ z p q)^2 := by
  unfold planeMetricRR planeMetricRF planeMetricFF verticalAreaDensity orientedPatchArea
  rw [mul_pow,div_pow,div_pow,sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (radialMetric_pos Z.2).le (add_nonneg (sq_nonneg _) (sq_nonneg _))))]
  field_simp [hp.ne',Z.1.ne'] <;> ring

theorem verticalAreaDensity_pos {M ρ z : ℝ} (hp : 0<ρ) (Z : z∈exteriorHeight M) (p q : ℝ) :
    0<verticalAreaDensity M ρ z p q := by
  apply mul_pos hp
  exact div_pos (sqrt_pos.mpr (add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (radialMetric_pos Z.2).le
    (add_nonneg (sq_nonneg _) (sq_nonneg _))))) (sq_pos_of_pos Z.1)

structure PlanarAnnulus (M R a b : ℝ) (v p q : ℝ→ℝ→ℝ) : Prop where
  ray : ∀φ∈Icc 0 (2*π),PlanarRay M a b (v φ) (p φ) (q φ)
  left : ∀φ∈Icc 0 (2*π),v φ a=properAltitude M R a
  right : ∀φ∈Icc 0 (2*π),v φ b=properAltitude M R b
  azimuth : ∀φ∈Ioo 0 (2*π),∀x∈Icc a b,HasDerivAt (fun θ=>v θ x) (q φ x) φ
  seam : EqOn (v 0) (v (2*π)) (Icc a b)
  areaContinuous : ContinuousOn (fun φ=>verticalRayArea M a b (v φ) (p φ) (q φ)) (Icc 0 (2*π))

def planarAnnulusArea (M a b : ℝ) (v p q : ℝ→ℝ→ℝ) :=
  ∫φ in 0..2*π,verticalRayArea M a b (v φ) (p φ) (q φ)

theorem planar_annulus_minimum {M R a b : ℝ} {v p q : ℝ→ℝ→ℝ} (hM : 0≤M) (hr : 0<R)
    (ap : 0<a) (ab : a≤b) (bR : b<R) (V : PlanarAnnulus M R a b v p q) :
    2*π*leafAnnulusRayArea M R a b≤planarAnnulusArea M a b v p q := by
  have pos : 0≤2*π := by positivity
  have C : IntervalIntegrable (fun φ=>verticalRayArea M a b (v φ) (p φ) (q φ)) volume 0 (2*π) := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le pos]; exact V.areaContinuous
  have H := intervalIntegral.integral_mono_on pos (f:=fun _=>leafAnnulusRayArea M R a b) intervalIntegrable_const C
    (fun φ h=>compact_planar_ray_minimum hM hr ap ab bR (V.ray φ h) (V.left φ h) (V.right φ h))
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,planarAnnulusArea] using H

theorem planar_annulus_rigidity {M R a b : ℝ} {v p q : ℝ→ℝ→ℝ} (hM : 0≤M) (hr : 0<R)
    (ap : 0<a) (ab : a<b) (bR : b<R) (V : PlanarAnnulus M R a b v p q)
    (eq : 2*π*leafAnnulusRayArea M R a b=planarAnnulusArea M a b v p q) :
    ∀φ∈Icc 0 (2*π),EqOn (v φ) (properAltitude M R) (Icc a b) := by
  intro θ hθ x hx
  by_contra n
  have Q := compact_planar_ray_strict hM hr ap ab bR (V.ray θ hθ) (V.left θ hθ) (V.right θ hθ) ⟨x,hx,n⟩
  have D := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f:=fun _=>leafAnnulusRayArea M R a b)
    (show (0:ℝ)<2*π by positivity) continuousOn_const V.areaContinuous
    (fun φ h=>compact_planar_ray_minimum hM hr ap ab.le bR (V.ray φ (Ioc_subset_Icc_self h))
      (V.left φ (Ioc_subset_Icc_self h)) (V.right φ (Ioc_subset_Icc_self h))) ⟨θ,hθ,Q⟩
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at D
  exact D.ne eq

#print axioms plane_induced_determinant
#print axioms planar_annulus_rigidity
end AdS4CFT3.DiskThermal.BlackBrane
