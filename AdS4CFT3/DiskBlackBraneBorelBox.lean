import AdS4CFT3.DiskBlackBraneBulkVolumeStability
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Automatic finite iterated integrals on compact cylinder boxes

The regularity needed by the variational inequality is analytic, not a
competitor surface parametrization. A bounded Borel kernel has finite
depth, radial, and angular integrals, with measurability of the successive
marginals supplied by Fubini's theorem. Agreement on the physical box
suffices; extensions used outside it never affect the answer.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def boxColumn {M R : ℝ} (B : ExteriorBox M R) (f : SpatialPoint→ℝ) (φ ρ : ℝ) :=
  ∫z in B.lower..B.upper,f (φ,ρ,z)
def boxRay {M R : ℝ} (B : ExteriorBox M R) (f : SpatialPoint→ℝ) (φ : ℝ) :=
  ∫ρ in B.a..B.b,boxColumn B f φ ρ

structure BoxIntegrable {M R : ℝ} (B : ExteriorBox M R) (f : SpatialPoint→ℝ) : Prop where
  column : ∀φ∈Icc 0 (2*π),∀ρ∈Icc B.a B.b,IntervalIntegrable (fun z=>f (φ,ρ,z)) volume B.lower B.upper
  ray : ∀φ∈Icc 0 (2*π),IntervalIntegrable (boxColumn B f φ) volume B.a B.b
  angular : IntervalIntegrable (boxRay B f) volume 0 (2*π)

theorem measurable_interval_marginal {X : Type*} [MeasurableSpace X] {f : X→ℝ→ℝ} {a b : ℝ}
    (ab : a≤b) (meas : Measurable (Function.uncurry f)) : Measurable (fun x=>∫z in a..b,f x z) := by
  simp only [intervalIntegral.integral_of_le ab]
  exact (meas.stronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc a b))).measurable

theorem finite_bounded_interval {f : ℝ→ℝ} {a b K : ℝ} (ab : a≤b) (mf : Measurable f)
    (bound : ∀z∈Icc a b,|f z|≤K) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ab]
  apply IntegrableOn.of_bound isCompact_Icc.measure_lt_top mf.aestronglyMeasurable K
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with z hz
  simpa only [Real.norm_eq_abs] using bound z hz

theorem bounded_interval_value {f : ℝ→ℝ} {a b K : ℝ} (ab : a≤b) (bound : ∀z∈Icc a b,|f z|≤K) :
    |∫z in a..b,f z|≤K*(b-a) := by
  have Q := intervalIntegral.norm_integral_le_of_norm_le_const (f:=f) (a:=a) (b:=b) (C:=K) (by
    intro z hz; rw [uIoc_of_le ab] at hz; simpa only [Real.norm_eq_abs] using bound z (Ioc_subset_Icc_self hz))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ab)] using Q

theorem box_borel_integrable {M R K : ℝ} (B : ExteriorBox M R) {f : SpatialPoint→ℝ} (meas : Measurable f)
    (bound : ∀φ∈Icc 0 (2*π),∀ρ∈Icc B.a B.b,∀z∈Icc B.lower B.upper,|f (φ,ρ,z)|≤K) : BoxIntegrable B f := by
  have C : Measurable (Function.uncurry (fun p:ℝ×ℝ=>fun z:ℝ=>f (p.1,p.2,z))) := by
    apply meas.comp; fun_prop
  have D := measurable_interval_marginal B.deep.le C
  have E : Measurable (boxRay B f) := measurable_interval_marginal B.radial.le D
  have P (φ : ℝ) (hφ : φ∈Icc 0 (2*π)) (ρ : ℝ) (hr : ρ∈Icc B.a B.b) :
      |boxColumn B f φ ρ|≤K*(B.upper-B.lower) := bounded_interval_value B.deep.le (bound φ hφ ρ hr)
  refine ⟨?_,?_,?_⟩
  · intro φ hφ ρ hr
    exact finite_bounded_interval B.deep.le (meas.comp (by fun_prop)) (bound φ hφ ρ hr)
  · intro φ hφ
    exact finite_bounded_interval B.radial.le (D.comp (measurable_const.prodMk measurable_id)) (P φ hφ)
  · exact finite_bounded_interval (show (0:ℝ)≤2*π by positivity) E
      (fun φ hφ=>bounded_interval_value B.radial.le (P φ hφ))

def boxEq {M R : ℝ} (B : ExteriorBox M R) (f g : SpatialPoint→ℝ) : Prop :=
  ∀φ∈Icc 0 (2*π),∀ρ∈Icc B.a B.b,∀z∈Icc B.lower B.upper,f (φ,ρ,z)=g (φ,ρ,z)

theorem BoxIntegrable.congr {M R : ℝ} {B : ExteriorBox M R} {f g : SpatialPoint→ℝ}
    (D : BoxIntegrable B f) (E : boxEq B f g) : BoxIntegrable B g := by
  have C {φ ρ : ℝ} (hφ : φ∈Icc 0 (2*π)) (hr : ρ∈Icc B.a B.b) : boxColumn B f φ ρ=boxColumn B g φ ρ := by
    apply intervalIntegral.integral_congr; intro z hz; rw [uIcc_of_le B.deep.le] at hz; exact E _ hφ _ hr _ hz
  constructor
  · intro φ hφ ρ hr
    apply (D.column φ hφ ρ hr).congr
    intro z hz; rw [uIoc_of_le B.deep.le] at hz; exact E _ hφ _ hr _ (Ioc_subset_Icc_self hz)
  · intro φ hφ; apply (D.ray φ hφ).congr
    intro ρ hr; rw [uIoc_of_le B.radial.le] at hr; exact C hφ (Ioc_subset_Icc_self hr)
  · apply D.angular.congr
    intro φ hφ; rw [uIoc_of_le (show (0:ℝ)≤2*π by positivity)] at hφ
    apply intervalIntegral.integral_congr
    intro ρ hr; rw [uIcc_of_le B.radial.le] at hr; exact C (Ioc_subset_Icc_self hφ) hr

#print axioms box_borel_integrable
end AdS4CFT3.DiskThermal.BlackBrane
