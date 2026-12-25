import AdS4CFT3.DistantDiskFLMDiracBesselFullLine
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Schläfli substitution and the exact general-order UV Gamma coefficient

Use the actual differentiable bijection u=(x/2)e^t from the real
line to (0,∞) in the established full exponential integral.
The x-rescaled Bessel kernel becomes the Euler Gamma integrand
times exp(−x²/(4u)). For positive ν the latter is dominated by the
integrable Euler density and tends pointwise to one. Consequently
x^ν K_ν(x)→2^(ν−1)Γ(ν) at x=0+.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel

def transform (x t : ℝ) := x/2*exp t
def regularEuler (ν x u : ℝ) := u^(ν-1)*exp (-u-x^2/(4*u))
def gammaDensity (ν u : ℝ) := u^(ν-1)*exp (-u)

theorem transform_d (x t : ℝ) : HasDerivAt (transform x) (transform x t) t := by
  unfold transform; exact (hasDerivAt_exp t).const_mul _

theorem transform_pos {x : ℝ} (X : 0<x) (t : ℝ) : 0<transform x t := by unfold transform; positivity

theorem transform_injective {x : ℝ} (X : 0<x) : Function.Injective (transform x) := by
  intro a b H
  unfold transform at H
  apply exp_injective
  exact (mul_right_inj' (half_pos X).ne').mp H

theorem image_exact {x : ℝ} (X : 0<x) : transform x '' (univ:Set ℝ)=Ioi (0:ℝ) := by
  ext u; constructor
  · rintro ⟨t,_,rfl⟩; exact transform_pos X t
  · intro U
    have U0 : 0<u := U
    refine ⟨log (2*u/x),mem_univ _,?_⟩
    unfold transform; rw [exp_log (by positivity)]; field_simp [X.ne']

theorem exponent_exact {x : ℝ} (X : 0<x) (t : ℝ) :
    -transform x t-x^2/(4*transform x t)= -x*cosh t := by
  unfold transform; rw [Real.cosh_eq,exp_neg]
  field_simp [X.ne',exp_ne_zero t] <;> ring

theorem jacobian_integrand {x : ℝ} (X : 0<x) (ν t : ℝ) :
    |transform x t| * regularEuler ν x (transform x t)=(x/2)^ν*fullKernel ν x t := by
  have P:=transform_pos X t; rw [abs_of_nonneg P.le]; unfold regularEuler
  rw [exponent_exact X]
  have R : transform x t*(transform x t)^(ν-1)=(transform x t)^ν := by
    rw [rpow_sub P ν 1,rpow_one]; field_simp [P.ne']
  rw [←mul_assoc,R]
  unfold transform fullKernel; rw [mul_rpow (half_pos X).le (exp_pos t).le,←exp_mul,exp_add]
  ring_nf

theorem schlafli {x : ℝ} (X : 0<x) (ν : ℝ) :
    x^ν*bessel ν x=2^(ν-1)*(∫u in Ioi (0:ℝ),regularEuler ν x u) := by
  have H:=integral_image_eq_integral_abs_deriv_smul
    (f:=transform x) (f':=transform x) (s:=univ) MeasurableSet.univ
    (fun t _=>(transform_d x t).hasDerivWithinAt) (fun a _ b _ e=>transform_injective X e) (regularEuler ν x)
  rw [image_exact X] at H
  simp only [setIntegral_univ,smul_eq_mul,jacobian_integrand X] at H
  rw [integral_const_mul,full_integral ν X] at H
  rw [H,rpow_sub zero_lt_two ν 1,rpow_one,div_rpow X.le zero_lt_two.le]
  have E : (2:ℝ)^ν≠0 := (rpow_pos_of_pos zero_lt_two _).ne'
  field_simp [E] <;> ring

theorem UV_gamma_integrability {ν : ℝ} (N : 0<ν) : IntegrableOn (gammaDensity ν) (Ioi (0:ℝ)) := by
  unfold gammaDensity
  simpa [mul_comm] using Real.GammaIntegral_convergent N

theorem gamma_limit {ν : ℝ} (N : 0<ν) :
    Tendsto (fun x:ℝ=>∫u in Ioi (0:ℝ),regularEuler ν x u) (𝓝[>] (0:ℝ)) (𝓝 (Real.Gamma ν)) := by
  let μ:=volume.restrict (Ioi (0:ℝ))
  have H:=UV_gamma_integrability N
  have C (x : ℝ) : ContinuousOn (regularEuler ν x) (Ioi (0:ℝ)) := by
    unfold regularEuler; fun_prop (disch:=first | intro u U; exact (mul_pos (by norm_num) U).ne' | intro u U; exact U.ne')
  have B : ∀ᶠ x:ℝ in 𝓝[>] 0, ∀ᵐu ∂μ,‖regularEuler ν x u‖≤gammaDensity ν u := by
    filter_upwards [self_mem_nhdsWithin] with x _
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (U:0<u)
    unfold regularEuler gammaDensity; rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (rpow_nonneg U.le _)
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))
  have P : ∀ᵐu ∂μ,Tendsto (fun x:ℝ=>regularEuler ν x u) (𝓝[>] (0:ℝ)) (𝓝 (gammaDensity ν u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u U
    have J : Continuous (fun x:ℝ=>regularEuler ν x u) := by unfold regularEuler; fun_prop
    have E : regularEuler ν 0 u=gammaDensity ν u := by simp [regularEuler,gammaDensity]
    rw [←E]; exact J.continuousAt.continuousWithinAt.tendsto
  have A : ∀ᶠ x:ℝ in 𝓝[>] 0,AEStronglyMeasurable (regularEuler ν x) μ :=
    Eventually.of_forall fun x=>(C x).aestronglyMeasurable measurableSet_Ioi
  have D:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) (F:=regularEuler ν) (f:=gammaDensity ν) (gammaDensity ν) A B H P
  rw [Real.Gamma_eq_integral N]; simpa [gammaDensity,mul_comm] using D

theorem UV_coefficient {ν : ℝ} (N : 0<ν) :
    Tendsto (fun x:ℝ=>x^ν*bessel ν x) (𝓝[>] (0:ℝ)) (𝓝 (2^(ν-1)*Real.Gamma ν)) := by
  apply ((gamma_limit N).const_mul (2^(ν-1))).congr'
  filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
  exact (schlafli X ν).symm

#print axioms schlafli
#print axioms gamma_limit
#print axioms UV_coefficient
end AdS4CFT3.DistantDiskFLM.DiracBessel
