import AdS4CFT3.DiskQESAngularWeakPeriodicAngleDerivative

/-!
# True height/angular-gradient Fourier moments of the periodic weak graph

The completed periodic height has an actual full-circle
weak derivative. Pair it with any continuous radial
amplitude times a true integer sine phase. The actual
physical angular gradient moment then equals minus
frequency times the height cosine moment in its tested
form. The result includes the actual seam and is not an
assumed periodic integration-by-parts rule for an L²
representative.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance fourierHeightDiskFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem continuous_chart_test_memLp {v : ℝ×ℝ→ℝ} (V : Continuous v):MemLp v 2 diskMeasure := by
  obtain ⟨C,C0,W⟩:=continuous_test_chart_bound V
  rw [memLp_two_iff_integrable_sq V.measurable.aestronglyMeasurable]
  apply (integrable_const (C^2)).mono' ((V.pow 2).measurable.aestronglyMeasurable)
  filter_upwards [ae_actual_depth,ae_actual_angular_chart] with x X Y
  change ‖v x^2‖≤C^2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) C0).mpr (by simpa only [Real.norm_eq_abs] using W x (Ioo_subset_Icc_self X) (Ioc_subset_Icc_self Y))

theorem continuous_full_angular_weighted_test_memLp {ψ : ℝ×ℝ→ℝ} (P : Continuous ψ):
    MemLp (fullAngularWeightedTest ψ) 2 diskMeasure := by
  obtain ⟨C,C0,W⟩:=continuous_test_chart_bound P
  have A:Measurable (fun x:ℝ×ℝ=>angularWeight x.1):=by unfold angularWeight ang;fun_prop
  have F:Measurable (fullAngularWeightedTest ψ):=P.measurable.div (continuous_sqrt.measurable.comp A)
  rw [memLp_two_iff_integrable_sq F.aestronglyMeasurable]
  apply (integrable_const ((C/2)^2)).mono' ((F.pow_const (2:ℕ)).aestronglyMeasurable)
  filter_upwards [ae_actual_depth,ae_actual_angular_chart] with x X Y
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) (div_nonneg C0 (by norm_num))).mpr
  have E:2≤sqrt (angularWeight x.1):=by
    have L:=sqrt_le_sqrt (disk_angular_weight_four X)
    norm_num at L;exact L
  unfold fullAngularWeightedTest
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact (div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using W x (Ioo_subset_Icc_self X) (Ioc_subset_Icc_self Y))
      (sqrt_nonneg _)).trans (div_le_div_of_nonneg_left C0 (by norm_num) E)

def periodicSineTest (η : ℝ→ℝ) (n : ℕ) (α : ℝ) (x : ℝ×ℝ) :=
  η x.1*sin ((n:ℝ)*x.2+α)

def periodicSineTestDerivative (η : ℝ→ℝ) (n : ℕ) (α : ℝ) (x : ℝ×ℝ) :=
  (n:ℝ)*η x.1*cos ((n:ℝ)*x.2+α)

theorem periodic_sine_actual_weak_test {η : ℝ→ℝ} (E : Continuous η) (n : ℕ) (α : ℝ):
    PeriodicAngularWeakTest (periodicSineTest η n α) (periodicSineTestDerivative η n α) := by
  have C:Continuous (periodicSineTest η n α):=by unfold periodicSineTest;fun_prop
  have D:Continuous (periodicSineTestDerivative η n α):=by unfold periodicSineTestDerivative;fun_prop
  refine ⟨?_,?_,fun t=>(D.comp (continuous_const.prodMk continuous_id)).continuousOn,
    continuous_chart_test_memLp D,continuous_full_angular_weighted_test_memLp C⟩
  · intro t;unfold periodicSineTest
    rw [show (n:ℝ)*(2*π)+α=α+(n:ℝ)*(2*π) by ring,sin_add_nat_mul_two_pi,mul_zero,zero_add]
  · intro t φ X;unfold periodicSineTest periodicSineTestDerivative
    apply ((((hasDerivAt_id' φ).const_mul (n:ℝ)).add_const α).sin.const_mul (η t)).congr_deriv
    ring

def weakPointwiseCosMoment (z : ℝ×ℝ→ℝ) (n : ℕ) (α t : ℝ) :=
  ∫φ in Ioc (0:ℝ) (2*π),z (t,φ)*cos ((n:ℝ)*φ+α)

def weakPointwiseSinMoment (z : ℝ×ℝ→ℝ) (n : ℕ) (α t : ℝ) :=
  ∫φ in Ioc (0:ℝ) (2*π),z (t,φ)*sin ((n:ℝ)*φ+α)

theorem actual_periodic_height_angular_moment_test {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) {u : DiskEnergyHilbert} (U : u∈periodicPhysicalClosure H P)
    {η : ℝ→ℝ} (E : Continuous η) (n : ℕ) (α : ℝ):
    let z:=physicalClosureHeight H (periodic_gradient_closure_le H P U)
    (∫t in Ioo (0:ℝ) 1,η t*((n:ℝ)*weakPointwiseCosMoment z n α t+weakPointwiseSinMoment (weakUnweightedA u) n α t))=0 := by
  dsimp only
  let z:=physicalClosureHeight H (periodic_gradient_closure_le H P U)
  have T:=periodic_sine_actual_weak_test E n α
  have L:=periodic_reconstructed_height_angular_full_weak_derivative H P U T
  have I:Integrable (fun x=>z x*periodicSineTestDerivative η n α x) diskMeasure:=
    (Lp.memLp z).integrable_mul T.height_test
  have J:Integrable (fun x=>weakUnweightedA u x*periodicSineTest η n α x) diskMeasure:=
    (weak_unweighted_angular_global_memLp u).integrable_mul (continuous_chart_test_memLp (by unfold periodicSineTest;fun_prop))
  let f:=fun x:ℝ×ℝ=>z x*periodicSineTestDerivative η n α x
  let g:=fun x:ℝ×ℝ=>weakUnweightedA u x*periodicSineTest η n α x
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let ν:=volume.restrict (Ioc (0:ℝ) (2*π))
  have I0:Integrable f (μ.prod ν):=I
  have J0:Integrable g (μ.prod ν):=J
  have L0:(∫x,f x ∂μ.prod ν)+(∫x,g x ∂μ.prod ν)=0:=L
  rw [integral_prod _ I0,integral_prod _ J0,←integral_add I0.integral_prod_left J0.integral_prod_left] at L0
  have C:(fun t=>(∫φ in Ioc (0:ℝ) (2*π),z (t,φ)*periodicSineTestDerivative η n α (t,φ))+
    (∫φ in Ioc (0:ℝ) (2*π),weakUnweightedA u (t,φ)*periodicSineTest η n α (t,φ)))=
      fun t=>η t*((n:ℝ)*weakPointwiseCosMoment z n α t+weakPointwiseSinMoment (weakUnweightedA u) n α t):=by
    funext t
    unfold weakPointwiseCosMoment weakPointwiseSinMoment
    have R:(∫φ in Ioc (0:ℝ) (2*π),z (t,φ)*periodicSineTestDerivative η n α (t,φ))=
        (η t*(n:ℝ))*(∫φ in Ioc (0:ℝ) (2*π),z (t,φ)*cos ((n:ℝ)*φ+α)):=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun φ=>by
        change z (t,φ)*((n:ℝ)*η t*cos ((n:ℝ)*φ+α))=η t*(n:ℝ)*(z (t,φ)*cos ((n:ℝ)*φ+α))
        ring
    have A:(∫φ in Ioc (0:ℝ) (2*π),weakUnweightedA u (t,φ)*periodicSineTest η n α (t,φ))=
        η t*(∫φ in Ioc (0:ℝ) (2*π),weakUnweightedA u (t,φ)*sin ((n:ℝ)*φ+α)):=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun φ=>by
        change weakUnweightedA u (t,φ)*(η t*sin ((n:ℝ)*φ+α))=η t*(weakUnweightedA u (t,φ)*sin ((n:ℝ)*φ+α))
        ring
    rw [R,A];ring

  change (∫t in Ioo (0:ℝ) 1,((∫φ in Ioc (0:ℝ) (2*π),z (t,φ)*periodicSineTestDerivative η n α (t,φ))+
    (∫φ in Ioc (0:ℝ) (2*π),weakUnweightedA u (t,φ)*periodicSineTest η n α (t,φ))))=0 at L0
  rwa [C] at L0

#print axioms actual_periodic_height_angular_moment_test
end AdS4CFT3.DiskQES.Angular
