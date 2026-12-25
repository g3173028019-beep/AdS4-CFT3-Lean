import AdS4CFT3.DiskQESAngularDualOptimalWeakCurl
import AdS4CFT3.DiskQESAngularPrescribedMeanZeroNoncompactCurrent

/-!
# Actual full-disk Green identity for regular inverse-gradient representatives

For actual C¹ radial and angular slope representatives
R,A and any C² periodic compact-in-depth stream ψ,
ordinary radial and periodic angular integration by
parts converts the exact physical weak curl work
  ∫(R ∂φψ−A ∂tψ)
into ∫ψ(∂t A−∂φ R). The full physical measure,
radial endpoint support and angular periodicity are
retained. The slopes need not themselves be compactly
supported or already assumed compatible.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

def classicalPhysicalInverseCurl (R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  compactChartPartialR A x-compactChartPartialA R x

theorem actual_chart_radial_hasDerivAt {f : ℝ×ℝ→ℝ} (C : ContDiff ℝ 1 f) (t φ : ℝ):
    HasDerivAt (fun x=>f (x,φ)) (compactChartPartialR f (t,φ)) t :=
  ((C.differentiable (by norm_num) (t,φ)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t φ)))

theorem actual_chart_angular_hasDerivAt {f : ℝ×ℝ→ℝ} (C : ContDiff ℝ 1 f) (t φ : ℝ):
    HasDerivAt (fun x=>f (t,x)) (compactChartPartialA f (t,φ)) φ :=
  ((C.differentiable (by norm_num) (t,φ)).hasFDerivAt.comp_hasDerivAt φ
    ((hasDerivAt_const φ t).prodMk (hasDerivAt_id' φ)))

theorem actual_regular_inverse_angular_green_slice {R ψ : ℝ×ℝ→ℝ}
    (C : ContDiff ℝ 1 R) (D : ContDiff ℝ 1 ψ)
    (P : CirclePeriodicGraph (compactChartGraph R)) (Q : CirclePeriodicGraph (compactChartGraph ψ))
    (t : ℝ):
    (∫φ in (0:ℝ)..2*π,compactChartPartialA R (t,φ)*ψ (t,φ)+
      R (t,φ)*compactChartPartialA ψ (t,φ))=0 := by
  have A:=compact_product_green_FTC (show (0:ℝ)≤2*π by positivity)
    (fun φ _=>actual_chart_angular_hasDerivAt C t φ) (fun φ _=>actual_chart_angular_hasDerivAt D t φ)
    (((actual_chart_partial_continuous_of_c1 C).2.comp (continuous_const.prodMk continuous_id)).continuousOn)
    (((actual_chart_partial_continuous_of_c1 D).2.comp (continuous_const.prodMk continuous_id)).continuousOn)
  have R0:R (t,2*π)=R (t,0):=by simpa only [zero_add,compactChartGraph] using P t 0
  have ψ0:ψ (t,2*π)=ψ (t,0):=by simpa only [zero_add,compactChartGraph] using Q t 0
  rw [R0,ψ0,sub_self] at A
  exact A

theorem actual_regular_inverse_radial_green_slice {A ψ : ℝ×ℝ→ℝ}
    (C : ContDiff ℝ 1 A) (D : ContDiff ℝ 1 ψ)
    (L : ∀φ,ψ (0,φ)=0) (R : ∀φ,ψ (1,φ)=0) (φ : ℝ):
    (∫t in (0:ℝ)..1,compactChartPartialR A (t,φ)*ψ (t,φ)+
      A (t,φ)*compactChartPartialR ψ (t,φ))=0 := by
  have W:=compact_product_green_FTC zero_le_one
    (fun t _=>actual_chart_radial_hasDerivAt C t φ) (fun t _=>actual_chart_radial_hasDerivAt D t φ)
    (((actual_chart_partial_continuous_of_c1 C).1.comp (continuous_id.prodMk continuous_const)).continuousOn)
    (((actual_chart_partial_continuous_of_c1 D).1.comp (continuous_id.prodMk continuous_const)).continuousOn)
  rw [L,R,mul_zero,mul_zero,sub_zero] at W
  exact W

theorem actual_regular_inverse_curl_green_full {R A ψ : ℝ×ℝ→ℝ}
    (CR : ContDiff ℝ 1 R) (CA : ContDiff ℝ 1 A) (D : ContDiff ℝ 1 ψ)
    (P : CirclePeriodicGraph (compactChartGraph R)) (Q : CirclePeriodicGraph (compactChartGraph ψ))
    (L : ∀φ,ψ (0,φ)=0) (T : ∀φ,ψ (1,φ)=0):
    (∫x,R x*compactChartPartialA ψ x-A x*compactChartPartialR ψ x ∂diskMeasure)=
      ∫x,classicalPhysicalInverseCurl R A x*ψ x ∂diskMeasure := by
  let f1:=fun x=>compactChartPartialA R x*ψ x
  let f2:=fun x=>R x*compactChartPartialA ψ x
  let f3:=fun x=>compactChartPartialR A x*ψ x
  let f4:=fun x=>A x*compactChartPartialR ψ x
  have I1:Integrable f1 diskMeasure:=
    (actual_prescribed_continuous_source_disk_memLp ((actual_chart_partial_continuous_of_c1 CR).2.mul D.continuous)).integrable (by norm_num)
  have I2:Integrable f2 diskMeasure:=
    (actual_prescribed_continuous_source_disk_memLp (CR.continuous.mul (actual_chart_partial_continuous_of_c1 D).2)).integrable (by norm_num)
  have I3:Integrable f3 diskMeasure:=
    (actual_prescribed_continuous_source_disk_memLp ((actual_chart_partial_continuous_of_c1 CA).1.mul D.continuous)).integrable (by norm_num)
  have I4:Integrable f4 diskMeasure:=
    (actual_prescribed_continuous_source_disk_memLp (CA.continuous.mul (actual_chart_partial_continuous_of_c1 D).1)).integrable (by norm_num)
  have X:(∫x,f1 x+f2 x ∂diskMeasure)=0:=by
    have I:Integrable (fun x=>f1 x+f2 x) diskMeasure:=I1.add I2
    unfold diskMeasure at I ⊢
    rw [integral_prod _ I]
    have V:(fun t=>∫φ in Ioc (0:ℝ) (2*π),f1 (t,φ)+f2 (t,φ))=fun _=>0:=by
      funext t
      rw [←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
      exact actual_regular_inverse_angular_green_slice CR D P Q t
    rw [V,integral_zero]
  have Y:(∫x,f3 x+f4 x ∂diskMeasure)=0:=by
    have I:Integrable (fun x=>f3 x+f4 x) diskMeasure:=I3.add I4
    unfold diskMeasure at I ⊢
    rw [integral_prod_symm _ I]
    have V:(fun φ=>∫t in Ioo (0:ℝ) 1,f3 (t,φ)+f4 (t,φ))=fun _=>0:=by
      funext φ
      rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
      exact actual_regular_inverse_radial_green_slice CA D L T φ
    rw [V,integral_zero]
  rw [integral_add I1 I2] at X
  rw [integral_add I3 I4] at Y
  change (∫x,f2 x-f4 x ∂diskMeasure)=∫x,(compactChartPartialR A x-compactChartPartialA R x)*ψ x ∂diskMeasure
  simp only [sub_mul]
  change (∫x,f2 x-f4 x ∂diskMeasure)=∫x,f3 x-f1 x ∂diskMeasure
  rw [integral_sub I2 I4,integral_sub I3 I1]
  linarith only [X,Y]

#print axioms actual_regular_inverse_curl_green_full
end AdS4CFT3.DiskQES.Angular
