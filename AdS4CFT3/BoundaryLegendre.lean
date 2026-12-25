import AdS4CFT3.ScalarContact
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Alternate Legendre transform of the supersymmetric boundary action

The quadratic/cubic boundary action is physical input (Freedman–Pilch–Pufu–Warner,
published JHEP06(2017)053, §8). We derive its stationary Taylor coefficients;
no assumption about the nonlinear second-order response is needed. The physical
inverse |p| leg is identified as an actual tempered distribution on ℝ³. -/
namespace AdS4CFT3.BoundaryLegendre
open CFT Real Set MeasureTheory FourierTransform TemperedDistribution CFT.Riesz
open scoped SchwartzMap FourierTransform
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
abbrev Bil (V : Type*) [AddCommGroup V] [Module ℝ V] := V→ₗ[ℝ]V→ₗ[ℝ]ℝ
abbrev Tri (V : Type*) [AddCommGroup V] [Module ℝ V] := V→ₗ[ℝ]V→ₗ[ℝ]V→ₗ[ℝ]ℝ

/-- Legendre boundary action on a source scaled by s. D is the symmetric
quadratic form with multiplier |p|; T contains tr(ABC) integrated over space. -/
def transformed (B C s : ℝ) (D : Bil V) (T : Tri V)
    (J : V→ₗ[ℝ]ℝ) (A : V) :=
  B*(-D A A/4+T A A A/(6*sqrt 2)-s*J A/C)

/-- For every second-order path coefficient b the transformed action has the
same quadratic and cubic Taylor coefficients. The equality includes an exact
polynomial remainder of order ≥4 (there are no unstated differentiability premises). -/
theorem stationary_jet {B C : ℝ} (hC : C≠0) (D : Bil V) (T : Tri V)
    (J : V→ₗ[ℝ]ℝ) (a b : V) (hs : ∀ u v,D u v=D v u)
    (hJ : ∀ v,J v= -(C/2)*D a v) :
    ∃ R : Polynomial ℝ, ∀ s : ℝ,
      transformed B C s D T J (s • a+s^2 • b)=
        B*(s^2*D a a/4+s^3*T a a a/(6*sqrt 2))+s^4*R.eval s := by
  let c₄ := B*(-D b b/4+(T b a a+T a b a+T a a b)/(6*sqrt 2))
  let c₅ := B*(T a b b+T b a b+T b b a)/(6*sqrt 2)
  let c₆ := B*T b b b/(6*sqrt 2)
  refine ⟨Polynomial.C c₄+Polynomial.X*Polynomial.C c₅+Polynomial.X^2*Polynomial.C c₆,?_⟩
  intro s
  simp only [transformed,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    Polynomial.eval_pow,c₄,c₅,c₆,hs b a,hJ]
  field_simp [hC,show sqrt 2≠0 by positivity] <;> ring

/-- Normalized |p|⁻¹ kernel for p=2πξ (mathlib Fourier convention). -/
def legDistribution : 𝓢'(E3,ℂ) :=
  (1/(2*(π:ℂ)^2)) • distribution (s:=1) (by norm_num) (by norm_num)

def kernel (x a : E3) := 1/(2*π^2*dist x a^2)

theorem leg_apply (f : 𝓢(E3,ℂ)) :
    legDistribution f = ∫ x:E3,kernel x 0 • f x := by
  change (1/(2*(π:ℂ)^2))*distribution (s:=1) (by norm_num) (by norm_num) f=_
  rw [distribution_apply,pair,←integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [kernel,dist_zero_right,power,show -(2*(1:ℝ))= -(2:ℝ) by ring,
    Real.rpow_neg (norm_nonneg _),Real.rpow_two,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem rieszOne : coefficient 1=π := by
  rw [coefficient,show (2*(1:ℝ)-3/2)=1/2 by norm_num,
    show (3/2:ℝ)-1=1/2 by norm_num,Real.Gamma_one_half_eq,Real.Gamma_one,
    ←Real.sqrt_eq_rpow,div_one,←sq,Real.sq_sqrt pi_pos.le]

theorem leg_fourier : 𝓕 legDistribution =
    (1/(2*(π:ℂ))) • distribution (s:=1/2) (by norm_num) (by norm_num) := by
  rw [legDistribution,fourier_smul,fourier_distribution,rieszOne]
  simp only [show (3/2:ℝ)-1=1/2 by norm_num]
  ext f
  change (1/(2*(π:ℂ)^2))*(π • distribution (s:=1/2) (by norm_num) (by norm_num) f)=
    (1/(2*(π:ℂ)))*distribution (s:=1/2) (by norm_num) (by norm_num) f
  rw [Complex.real_smul]
  field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_pos.ne']

theorem leg_symbol (f : 𝓢(E3,ℂ)) :
    (𝓕 legDistribution) f=∫ ξ:E3,(1/(2*π*‖ξ‖):ℝ) • f ξ := by
  rw [leg_fourier]
  change (1/(2*(π:ℂ)))*distribution (s:=1/2) (by norm_num) (by norm_num) f=_
  rw [distribution_apply,pair,←integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ξ
  simp [power,show -(2*(1/2:ℝ))= -1 by norm_num,Real.rpow_neg_one,
    Complex.real_smul,div_eq_inv_mul,mul_comm,mul_assoc,mul_left_comm]

#print axioms stationary_jet
#print axioms leg_symbol
end
end AdS4CFT3.BoundaryLegendre
