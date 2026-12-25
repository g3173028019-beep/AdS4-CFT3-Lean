import AdS4CFT3.ScalarBoundaryTrace
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT MeasureTheory Set Real
noncomputable section

/-- Exact normalization of the AdS₄ scalar kernel. The Gaussian and Gamma
moments are taken in different orders; Fubini integrability is proved, not
assumed. In particular the constant depends on the three-dimensional boundary
measure used by the geometry and limit theorems. -/
theorem kernelMass_gamma {d : ℝ} (hd : 3/2 < d) :
    kernelMass d = Real.pi^(3/2 : ℝ)*Real.Gamma (d-3/2) / Real.Gamma d := by
  let σ : Measure ℝ := volume.restrict (Ioi 0)
  let L := fun (v : E3) (t : ℝ) => t^(d-1) * Real.exp (-((1+‖v‖^2)*t))
  have hdp : 0 < d := by linarith
  have hγ := Real.Gamma_pos_of_pos hdp
  have innerTime (v : E3) : (∫ t, L v t ∂σ) = kernelShape d v * Real.Gamma d := by
    change (∫ t : ℝ in Ioi 0, t^(d-1)*Real.exp (-((1+‖v‖^2)*t))) = _
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hdp (by positivity)]
    simp only [kernelShape, one_div, Real.rpow_neg_eq_inv_rpow]
  have hmeas : AEStronglyMeasurable (Function.uncurry L) ((volume : Measure E3).prod σ) := by
    apply Measurable.aestronglyMeasurable
    change Measurable (fun (x : E3 × ℝ) => x.2^(d-1) * Real.exp (-((1+‖x.1‖^2)*x.2)))
    fun_prop
  have hprod : Integrable (Function.uncurry L) ((volume : Measure E3).prod σ) := by
    apply (integrable_prod_iff hmeas).2
    constructor
    · exact Filter.Eventually.of_forall (fun v => Integrable.of_integral_ne_zero
        ((innerTime v) ▸ (mul_pos (Real.rpow_pos_of_pos (by positivity) _) hγ).ne'))
    · apply ((kernelShape_integrable hd).mul_const (Real.Gamma d)).congr
      refine Filter.Eventually.of_forall (fun v => ?_)
      change kernelShape d v * Real.Gamma d = ∫ t, ‖L v t‖ ∂σ
      rw [←innerTime]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      exact (Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _)
        (Real.exp_pos _).le)).symm
  have hspace (t : ℝ) (ht : 0 < t) :
      (∫ v : E3, L v t) = Real.pi^(3/2 : ℝ)*(Real.exp (-t)*t^(d-3/2-1)) := by
    have hfin : Module.finrank ℝ E3 = 3 := by simp [E3]
    have hf : (fun v : E3 => L v t) = fun v : E3 => (t^(d-1)*Real.exp (-t)) * Real.exp (-t * ‖v‖^2) := by
      funext v
      change t^(d-1)*Real.exp (-((1+‖v‖^2)*t)) = _
      rw [show -((1+‖v‖^2)*t) = -t + (-t)*‖v‖^2 by ring, Real.exp_add]
      ring
    rw [hf, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm ht,
      hfin, Nat.cast_ofNat, Real.div_rpow Real.pi_pos.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
    calc
      _ = Real.pi^(3/2 : ℝ)*(Real.exp (-t)*(t^(d-1) * t^(-(3/2) :ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add ht, show d-1 + -(3/2 : ℝ) = d-3/2-1 by ring]
  apply (eq_div_iff hγ.ne').2
  calc
    kernelMass d * Real.Gamma d = ∫ v : E3, ∫ t, L v t ∂σ := by
      simp_rw [innerTime]
      exact (integral_mul_const (Real.Gamma d) (kernelShape d)).symm
    _ = ∫ t, ∫ v : E3, L v t ∂volume ∂σ := integral_integral_swap hprod
    _ = ∫ t, Real.pi^(3/2 : ℝ)*(Real.exp (-t)*t^(d-3/2-1)) ∂σ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      exact hspace t ht
    _ = _ := by
      rw [integral_const_mul, Real.Gamma_eq_integral (sub_pos.mpr hd)]

/-- For the conformal scalar Δ=2 branch the kernel normalization is π⁻². -/
theorem kernelMass_two : kernelMass 2 = Real.pi^2 := by
  rw [kernelMass_gamma (by norm_num : (3/2 : ℝ)<2), show (2:ℝ)-3/2=1/2 by norm_num,
    Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have hg : Real.Gamma 2 = 1 := by simp
  rw [hg, div_one, ← Real.rpow_add Real.pi_pos, show (3/2 : ℝ)+1/2=2 by norm_num]
  norm_num

#print axioms kernelMass_gamma
#print axioms kernelMass_two
end
end AdS4CFT3.Scalar
