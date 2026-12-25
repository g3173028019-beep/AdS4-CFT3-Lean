import AdS4CFT3.DistantDiskFLMDiracBesselKernel

/-!
# Differentiating the actual infinite modified-Bessel integral

For x near any x₀>0, the x derivative is dominated by the already
integrable majorant with x₀/2 and weight |ν|+1. This proves the
derivative-under-the-integral theorem for every real order.
The elementary cosh addition formula supplies the two neighboring
orders; no recurrence is assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel

def derivative (ν x t : ℝ) := -cosh t*integrand ν x t

theorem kernel_d (ν x t : ℝ) :
    HasDerivAt (fun x=>integrand ν x t) (derivative ν x t) x := by
  simp only [integrand,derivative]
  apply (((((hasDerivAt_id' x).neg).mul_const (cosh t)).exp).mul_const (cosh (ν*t))).congr_deriv
  simp only [Pi.neg_apply]; ring

theorem derivative_bound {x₀ x t : ℝ} (X : 0<x₀) (V : x₀/2≤x) (T : 0≤t) (ν : ℝ) :
    ‖derivative ν x t‖≤majorant (x₀/2) (|ν|+1) t := by
  have e : exp (-x*cosh t)≤exp (-(x₀/2)*cosh t) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [V]) (cosh_pos _).le)
  have C:=cosh_exp_bound t; rw [abs_of_nonneg T] at C
  have S:=cosh_exp_bound (ν*t); rw [abs_mul,abs_of_nonneg T] at S
  unfold derivative integrand majorant; rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (cosh_pos _).le,
    abs_mul,abs_of_nonneg (exp_pos _).le,abs_of_nonneg (cosh_pos _).le]
  calc _≤exp t*(exp (-(x₀/2)*cosh t)*exp (|ν| * t)) :=
         mul_le_mul C (mul_le_mul e S (cosh_pos _).le (exp_pos _).le) (mul_nonneg (exp_pos _).le (cosh_pos _).le) (exp_pos _).le
       _=_ := by rw [←exp_add,←exp_add]; congr 1; ring

theorem differentiation {x : ℝ} (X : 0<x) (ν : ℝ) :
    HasDerivAt (bessel ν) (∫t in Ioi (0:ℝ),derivative ν x t) x := by
  let μ:=volume.restrict (Ioi (0:ℝ))
  let s:=Ioi (x/2)
  have S : s∈𝓝 x:=Ioi_mem_nhds (by linarith)
  have C (x : ℝ) : Continuous (integrand ν x) := by unfold integrand; fun_prop
  have D : Continuous (derivative ν x) := by unfold derivative integrand; fun_prop
  have B : ∀ᵐ t ∂μ,∀y∈s,‖derivative ν y t‖≤majorant (x/2) (|ν|+1) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    exact fun y (Y:y∈s)=>derivative_bound X Y.le T.le ν
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=fun x=>integrand ν x)
    (F':=fun x=>derivative ν x) S
    (Eventually.of_forall fun y=>(C y).aestronglyMeasurable) (kernel_integrable X ν) D.aestronglyMeasurable B
    (majorant_integrable (half_pos X) (|ν|+1))
    (Eventually.of_forall fun t y _=>kernel_d ν y t)
  exact H.2

theorem derivative_orders (ν x t : ℝ) :
    derivative ν x t= -(integrand (ν+1) x t+integrand (ν-1) x t)/2 := by
  unfold derivative integrand
  rw [add_mul,sub_mul,one_mul,cosh_add,cosh_sub]; ring

theorem bessel_derivative {x : ℝ} (X : 0<x) (ν : ℝ) :
    HasDerivAt (bessel ν) (-(bessel (ν+1) x+bessel (ν-1) x)/2) x := by
  apply (differentiation X ν).congr_deriv; simp_rw [derivative_orders]
  rw [integral_div,integral_neg,integral_add (kernel_integrable X _) (kernel_integrable X _)]; rfl

#print axioms differentiation
#print axioms bessel_derivative
end AdS4CFT3.DistantDiskFLM.DiracBessel
