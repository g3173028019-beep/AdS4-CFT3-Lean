import AdS4CFT3.DistantDiskFLMDiracBesselKernel
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Symmetric and full-line versions of the actual Bessel integral

The two exponential terms in cosh(νt) are related by reflection of
the full line, with the same positive integrable majorant. This
justifies replacing the half-line cosh integral by one half of
the nonsymmetric exponential integral before making the UV
Schläfli substitution.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel

def fullKernel (ν x t : ℝ) := exp (-x*cosh t+ν*t)

theorem full_reflection (ν x t : ℝ) : fullKernel ν x (-t)=fullKernel (-ν) x t := by unfold fullKernel; rw [cosh_neg]; congr 1; ring

theorem full_pos_integrable {x : ℝ} (X : 0<x) (ν : ℝ) :
    IntegrableOn (fullKernel ν x) (Ioi (0:ℝ)) := by
  apply (majorant_integrable X |ν|).mono'
  · have C : Continuous (fullKernel ν x) := by unfold fullKernel; fun_prop
    exact C.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    unfold fullKernel majorant; rw [Real.norm_eq_abs,abs_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self ν) T.le) _)

theorem full_neg_integrable {x : ℝ} (X : 0<x) (ν : ℝ) :
    IntegrableOn (fullKernel ν x) (Iio (0:ℝ)) := by
  have J : IntegrableOn (fun t:ℝ=>fullKernel (-ν) x (-t)) (Iio (-(0:ℝ))) :=
    (full_pos_integrable X (-ν)).comp_neg_Iio
  rw [neg_zero] at J
  have E : (fun t:ℝ=>fullKernel (-ν) x (-t))=fullKernel ν x := by
    funext t; rw [full_reflection,neg_neg]
  rwa [E] at J

theorem half_reflect (ν x : ℝ) :
    (∫t in Iio (0:ℝ),fullKernel ν x t)=(∫t in Ioi (0:ℝ),fullKernel (-ν) x t) := by
  have E : (fun t:ℝ=> -t) '' Ioi (0:ℝ)=Iio 0 := by
    ext t; constructor
    · rintro ⟨y,Y,rfl⟩; exact show -y<0 from neg_neg_of_pos (show 0<y from Y)
    · intro T; exact ⟨-t,show 0< -t from neg_pos.mpr (show t<0 from T),neg_neg t⟩
  have D:=integral_image_eq_integral_abs_deriv_smul
    (f:=fun t:ℝ=> -t) (f':=fun _=> -1) (s:=Ioi (0:ℝ)) measurableSet_Ioi
    (fun t _=>(hasDerivAt_neg' t).hasDerivWithinAt) (fun a _ b _ e=>neg_injective e) (fullKernel ν x)
  rw [E] at D; simpa [full_reflection] using D

theorem full_integral (ν : ℝ) {x : ℝ} (X : 0<x) :
    (∫t:ℝ,fullKernel ν x t)=2*bessel ν x := by
  have A:=full_neg_integrable X ν; have B:=full_pos_integrable X ν
  have A1 : IntegrableOn (fullKernel ν x) (Iic (0:ℝ)) := by rwa [integrableOn_Iic_iff_integrableOn_Iio]
  rw [←intervalIntegral.integral_Iic_add_Ioi A1 B,integral_Iic_eq_integral_Iio,half_reflect ν x]
  have D:=integral_add (full_pos_integrable X (-ν)) B
  rw [←D]; unfold bessel; rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi; intro t _
  unfold fullKernel integrand; simp [Real.cosh_eq,exp_add,neg_mul]; ring

#print axioms full_neg_integrable
#print axioms half_reflect
#print axioms full_integral
end AdS4CFT3.DistantDiskFLM.DiracBessel
