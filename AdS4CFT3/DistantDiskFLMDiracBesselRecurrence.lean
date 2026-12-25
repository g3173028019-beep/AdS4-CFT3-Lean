import AdS4CFT3.DistantDiskFLMDiracBesselDerivative
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The adjacent-order modified-Bessel relation is a vanishing boundary term

Integrate the true t derivative of exp(−x cosh t)sinh(νt).
Both endpoints vanish: t=0 by sinh zero and infinity by the
absolute exponential majorant already established on the half-line.
This derives K_{ν+1}−K_{ν−1}=2ν K_ν/x for any real ν, so the
normalizable radial spinor solution is not an assumed Bessel ansatz.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel

def primitive (ν x t : ℝ) := exp (-x*cosh t)*sinh (ν*t)
def boundaryDensity (ν x t : ℝ) :=
  ν*integrand ν x t-x/2*(integrand (ν+1) x t-integrand (ν-1) x t)

theorem primitive_d (ν x t : ℝ) : HasDerivAt (primitive ν x) (boundaryDensity ν x t) t := by
  have A:=((hasDerivAt_cosh t).const_mul (-x)).exp
  have B:=((hasDerivAt_id' t).const_mul ν).sinh
  apply (A.fun_mul B).congr_deriv; unfold boundaryDensity integrand
  rw [add_mul,sub_mul,one_mul,cosh_add,cosh_sub]; ring

theorem primitive_bound {t : ℝ} (T : 0≤t) (ν x : ℝ) : |primitive ν x t|≤majorant x |ν| t := by
  unfold primitive majorant; rw [abs_mul,abs_of_nonneg (exp_pos _).le,exp_add]
  have H:=sinh_exp_bound (ν*t); rw [abs_mul,abs_of_nonneg T] at H
  exact mul_le_mul_of_nonneg_left H (exp_pos _).le

theorem primitive_at_infty {x : ℝ} (X : 0<x) (ν : ℝ) :
    Tendsto (primitive ν x) atTop (𝓝 0) := by
  have E : Tendsto (fun t:ℝ=>exp (-t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  apply squeeze_zero_norm' _ E
  filter_upwards [eventually_ge_atTop (4*(|ν|+1)/x)] with t T
  have T0 : 0≤t := (by positivity : 0≤4*(|ν|+1)/x).trans T
  rw [Real.norm_eq_abs]
  exact (primitive_bound T0 ν x).trans (majorant_tail X |ν| (by simpa using T))

theorem adjacent_order_relation {x : ℝ} (X : 0<x) (ν : ℝ) :
    bessel (ν+1) x-bessel (ν-1) x=2*ν/x*bessel ν x := by
  have I : IntegrableOn (boundaryDensity ν x) (Ioi (0:ℝ)) :=
    ((kernel_integrable X ν).const_mul ν).sub (((kernel_integrable X (ν+1)).sub (kernel_integrable X (ν-1))).const_mul (x/2))
  have Q:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun t _=>primitive_d ν x t) I (primitive_at_infty X ν)
  have H : (∫t in Ioi (0:ℝ),boundaryDensity ν x t)=0 := by simpa [primitive] using Q
  unfold boundaryDensity at H
  have F:=integral_sub ((kernel_integrable X ν).const_mul ν) (((kernel_integrable X (ν+1)).sub (kernel_integrable X (ν-1))).const_mul (x/2))
  simp only [Pi.sub_apply] at F; rw [F,integral_const_mul,integral_const_mul] at H
  have D:=integral_sub (kernel_integrable X (ν+1)) (kernel_integrable X (ν-1))
  rw [D] at H
  change ν*bessel ν x-x/2*(bessel (ν+1) x-bessel (ν-1) x)=0 at H
  field_simp [X.ne']; nlinarith only [H]

theorem upper_order_derivative {x : ℝ} (X : 0<x) (ν : ℝ) :
    HasDerivAt (bessel ν) (ν/x*bessel ν x-bessel (ν+1) x) x := by
  have R:=adjacent_order_relation X ν
  apply (bessel_derivative X ν).congr_deriv; field_simp [X.ne'] at R ⊢; nlinarith only [R]

theorem lower_order_derivative {x : ℝ} (X : 0<x) (ν : ℝ) :
    HasDerivAt (bessel ν) (-(ν/x)*bessel ν x-bessel (ν-1) x) x := by
  have R:=adjacent_order_relation X ν
  apply (bessel_derivative X ν).congr_deriv; field_simp [X.ne'] at R ⊢; nlinarith only [R]

#print axioms primitive_at_infty
#print axioms adjacent_order_relation
#print axioms upper_order_derivative
end AdS4CFT3.DistantDiskFLM.DiracBessel
