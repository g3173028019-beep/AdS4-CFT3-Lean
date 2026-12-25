import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Bulk one-loop mutual information: actual modular integral for distant disks

Agón–Faulkner (arXiv:1511.07462, eqs. 3.15–3.17) reduce the replica
analytic continuation for a lowest scalar to a real modular integral.
We take that replica/OPE step as independent QFT input, not its
evaluation. A genuine sigmoid substitution identifies the full
integrable cosh kernel with an Euler beta integral, with both infinities
handled and the normalization kept separate from the two disk radii.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DistantDiskFLM

def density (d x : ℝ) := (x*(1-x))^(2*d)
def modWeight (x : ℝ) := sigmoid x*(1-sigmoid x)
def kernel (d x : ℝ) := (modWeight x)^(2*d+1)
def primitive (d x : ℝ) := ∫t in (0:ℝ)..x,density d t
def betaValue (d : ℝ) := primitive d 1
def coefficient (d : ℝ) := (4:ℝ)^(2*d)/2*∫x:ℝ,kernel d x

theorem weight_pos (x : ℝ) : 0<modWeight x := mul_pos (sigmoid_pos _) (sub_pos.mpr (sigmoid_lt_one _))
theorem weight_cosh (x : ℝ) : modWeight x=((2*cosh (x/2))^2)⁻¹ := by
  have ex : exp (-x)*exp x=1 := by rw [←exp_add,neg_add_cancel,exp_zero]
  have P : (1+exp (-x))*(1+exp x)=2+2*cosh x := by
    rw [cosh_eq]; linarith only [ex]
  have Q:=cosh_two_mul (x/2); rw [show 2*(x/2)=x by ring] at Q
  unfold modWeight; rw [←sigmoid_neg,sigmoid_def,sigmoid_def,neg_neg,←mul_inv,P]
  congr 1; linarith only [Q,cosh_sq_sub_sinh_sq (x/2)]

theorem physical_kernel (d x : ℝ) : kernel d x=(2*cosh (x/2))^(-4*d-2) := by
  have h : 0<2*cosh (x/2) := mul_pos two_pos (cosh_pos _)
  unfold kernel; rw [weight_cosh,←rpow_neg_one,←rpow_two,←rpow_mul h.le,←rpow_mul h.le]
  congr 1; ring

theorem beta_cont {d : ℝ} (D : 0≤d) : Continuous (density d) := by
  unfold density; exact (continuous_rpow_const (mul_nonneg (by norm_num : 0≤(2:ℝ)) D)).comp
    (continuous_id.mul (continuous_const.sub continuous_id))

theorem kernel_continuous (d : ℝ) : Continuous (kernel d) := by
  apply continuous_iff_continuousAt.mpr; intro x
  have C : Continuous modWeight := continuous_sigmoid.mul (continuous_const.sub continuous_sigmoid)
  exact C.continuousAt.rpow_const (Or.inl (weight_pos x).ne')

theorem primitive_deriv {d : ℝ} (D : 0≤d) (x : ℝ) : HasDerivAt (primitive d) (density d x) x :=
  intervalIntegral.integral_hasDerivAt_right ((beta_cont D).intervalIntegrable _ _)
    (beta_cont D).aestronglyMeasurable.stronglyMeasurableAtFilter (beta_cont D).continuousAt

theorem substitution {d : ℝ} (D : 0≤d) (x : ℝ) :
    HasDerivAt (fun s=>primitive d (sigmoid s)) (kernel d x) x := by
  apply ((primitive_deriv D (sigmoid x)).comp x (hasDerivAt_sigmoid x)).congr_deriv
  unfold kernel; rw [rpow_add_one (weight_pos x).ne']; rfl

theorem finite_modular {d : ℝ} (D : 0≤d) (a b : ℝ) :
    (∫s in a..b,kernel d s)=primitive d (sigmoid b)-primitive d (sigmoid a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s=>primitive d (sigmoid s))
    (fun s _=>substitution D s) ((kernel_continuous d).intervalIntegrable _ _)

theorem modular_cut_limit {d : ℝ} (D : 0≤d) :
    Tendsto (fun T:ℝ=>∫s in (-T)..T,kernel d s) atTop (𝓝 (betaValue d)) := by
  have C : Continuous (primitive d) := continuous_iff_continuousAt.mpr (fun x=>(primitive_deriv D x).continuousAt)
  have L:=C.continuousAt.tendsto.comp (tendsto_sigmoid_atBot.comp tendsto_neg_atTop_atBot)
  have R:=C.continuousAt.tendsto.comp tendsto_sigmoid_atTop
  have J:=R.sub L; rw [show primitive d 0=0 by simp [primitive],sub_zero] at J
  exact J.congr (fun T=>(finite_modular D (-T) T).symm)

theorem full_modular_integral {d : ℝ} (D : 0≤d) :
    Integrable (kernel d) ∧ (∫s:ℝ,kernel d s)=betaValue d := by
  have K:=modular_cut_limit D
  have L : Tendsto (fun T:ℝ=>∫s in (-T)..T,‖kernel d s‖) atTop (𝓝 (betaValue d)) :=
    K.congr (fun T=>intervalIntegral.integral_congr (fun s _=>(Real.norm_of_nonneg (rpow_nonneg (weight_pos s).le (2*d+1))).symm))
  have I:=integrable_of_intervalIntegral_norm_tendsto (betaValue d)
    (fun T:ℝ=>((kernel_continuous d).intervalIntegrable (-T) T).1) tendsto_neg_atTop_atBot tendsto_id L
  exact ⟨I,tendsto_nhds_unique (intervalIntegral_tendsto_integral I tendsto_neg_atTop_atBot tendsto_id) K⟩

theorem scalar_coefficient {d : ℝ} (D : 0≤d) : coefficient d=(4:ℝ)^(2*d)/2*betaValue d := by
  rw [coefficient,(full_modular_integral D).2]

#print axioms full_modular_integral
end AdS4CFT3.DistantDiskFLM
