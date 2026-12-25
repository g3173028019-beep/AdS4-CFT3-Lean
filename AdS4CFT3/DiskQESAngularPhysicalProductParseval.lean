import AdS4CFT3.DiskQESAngularActualCircleParseval
import AdS4CFT3.DiskQESAngularWeakFourierWeightedBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exact Parseval identity on the actual physical disk product chart
Take any genuinely L² scalar physical chart representative.
By measured Fubini, for almost every physical depth its
actual angular slice is L². Apply the genuine interval
Parseval theorem to each such slice. The real moments are
measurable (actual integrable Fourier pairings), and the
pointwise nonnegative summable energy series has an
integrable majorant given by the actual angular L² integral.
Mathlib dominated convergence for series therefore
interchanges the actual radial integral and integer
frequency energy sum. This is a full measured physical
chart identity, not finite-mode or pointwise-series input.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def physicalSignedCosMoment (z : ℝ×ℝ→ℝ) (m : ℤ) (t : ℝ) :=
  circleRealCosMoment (fun φ=>z (t,φ)) m
def physicalSignedSinMoment (z : ℝ×ℝ→ℝ) (m : ℤ) (t : ℝ) :=
  circleRealSinMoment (fun φ=>z (t,φ)) m

def physicalSignedMomentDensity (z : ℝ×ℝ→ℝ) (m : ℤ) (t : ℝ) :=
  (physicalSignedCosMoment z m t)^2+(physicalSignedSinMoment z m t)^2

theorem actual_physical_signed_cos_moment_integrable {z : ℝ×ℝ→ℝ} (Z : MemLp z 2 diskMeasure) (m : ℤ):
    IntegrableOn (physicalSignedCosMoment z m) (Ioo (0:ℝ) 1) volume := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let ν:=volume.restrict (Ioc (0:ℝ) (2*π))
  letI : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance
  have I:Integrable z diskMeasure:=Z.integrable (by norm_num)
  have C:Continuous (fun x:ℝ×ℝ=>cos ((m:ℝ)*x.2)):=by fun_prop
  have E:Integrable (fun x=>z x*cos ((m:ℝ)*x.2)) diskMeasure:=by
    apply I.norm.mono' (I.aestronglyMeasurable.mul C.aestronglyMeasurable)
    exact ae_of_all _ fun x=>by
      change ‖z x*cos ((m:ℝ)*x.2)‖≤‖z x‖
      rw [norm_mul,Real.norm_eq_abs (cos _)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one _) (norm_nonneg (z x))
  have E0:Integrable (fun x=>z x*cos ((m:ℝ)*x.2)) (μ.prod ν):=E
  exact E0.integral_prod_left

theorem actual_physical_signed_sin_moment_integrable {z : ℝ×ℝ→ℝ} (Z : MemLp z 2 diskMeasure) (m : ℤ):
    IntegrableOn (physicalSignedSinMoment z m) (Ioo (0:ℝ) 1) volume := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let ν:=volume.restrict (Ioc (0:ℝ) (2*π))
  letI : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance
  have I:Integrable z diskMeasure:=Z.integrable (by norm_num)
  have C:Continuous (fun x:ℝ×ℝ=>sin ((m:ℝ)*x.2)):=by fun_prop
  have E:Integrable (fun x=>z x*sin ((m:ℝ)*x.2)) diskMeasure:=by
    apply I.norm.mono' (I.aestronglyMeasurable.mul C.aestronglyMeasurable)
    exact ae_of_all _ fun x=>by
      change ‖z x*sin ((m:ℝ)*x.2)‖≤‖z x‖
      rw [norm_mul,Real.norm_eq_abs (sin _)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_sin_le_one _) (norm_nonneg (z x))
  have E0:Integrable (fun x=>z x*sin ((m:ℝ)*x.2)) (μ.prod ν):=E
  exact E0.integral_prod_left

theorem actual_physical_product_parseval {z : ℝ×ℝ→ℝ} (Z : MemLp z 2 diskMeasure):
    HasSum (fun m:ℤ=>∫t in Ioo (0:ℝ) 1,physicalSignedMomentDensity z m t)
      ((2*π)*(∫x,(z x)^2 ∂diskMeasure)) := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let ν:=volume.restrict (Ioc (0:ℝ) (2*π))
  let f:=physicalSignedMomentDensity z
  let g:=fun t=>(2*π)*(∫φ,z (t,φ)^2 ∂ν)
  have I:Integrable (fun x=>z x^2) (μ.prod ν):=Z.integrable_sq
  have Z0:AEStronglyMeasurable z (μ.prod ν):=Z.aestronglyMeasurable
  have G:Integrable g μ:=I.integral_prod_left.const_mul _
  have E:∀m:ℤ,AEStronglyMeasurable (f m) μ:=by
    intro m
    have C:=actual_physical_signed_cos_moment_integrable Z m
    have D:=actual_physical_signed_sin_moment_integrable Z m
    exact (C.aestronglyMeasurable.pow 2).add (D.aestronglyMeasurable.pow 2)
  have N:∀m t,0≤f m t:=fun m t=>add_nonneg (sq_nonneg _) (sq_nonneg _)
  have S:∀ᵐt ∂μ,HasSum (fun m=>f m t) (g t):=by
    filter_upwards [I.prod_right_ae,Z0.prodMk_left] with t R A
    have X:MemLp (fun φ=>z (t,φ)) 2 ν:=(memLp_two_iff_integrable_sq A).mpr R
    exact actual_circle_real_parseval X
  have V:(fun t=>∑'m,f m t)=ᵐ[μ] g:=S.mono fun _ T=>T.tsum_eq
  have SI:Integrable (fun t=>∑'m,f m t) μ:=G.congr V.symm
  have H:=hasSum_integral_of_dominated_convergence (μ:=μ) (F:=f) (f:=g) f E
    (fun m=>ae_of_all _ fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (N m t)])
    (S.mono fun _ T=>T.summable) SI S
  have E0:(∫t,g t ∂μ)=(2*π)*(∫x,z x^2 ∂diskMeasure):=by
    unfold g
    rw [integral_const_mul,←integral_prod _ I]
    rfl
  rwa [E0] at H

#print axioms actual_physical_product_parseval
end AdS4CFT3.DiskQES.Angular
