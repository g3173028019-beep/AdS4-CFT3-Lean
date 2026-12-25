import AdS4CFT3.DistantDiskFLMDiracBesselRecurrence
import AdS4CFT3.DistantDiskFLMDiracRadialLadder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exact arbitrary-real-mass Euclidean AdS₄ Dirac radial solution

The convergent Bessel integrals and their verified neighboring
derivatives give f(z)=sqrt(z)K_{m−1/2}(pz),
g(z)=−sqrt(z)K_{m+1/2}(pz), for every real m=m_bulk L and p>0.
They solve the actual coupled reduced Dirac system. The positive
integral and a genuine uniform exponential bound at large argument
give a nontrivial regular infrared branch, not merely a candidate
special-function expression.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel
open DiracRadial

def spinor (p m : ℝ) : Pair :=
  ⟨fun z=>z^(1/2:ℝ)*bessel (m-1/2) (p*z),fun z=> -(z^(1/2:ℝ)*bessel (m+1/2) (p*z))⟩

theorem sqrt_d {z : ℝ} (Z : 0<z) :
    HasDerivAt (fun z:ℝ=>z^(1/2:ℝ)) (z^(1/2:ℝ)/(2*z)) z := by
  apply (Real.hasDerivAt_rpow_const (p:=(1/2:ℝ)) (Or.inl Z.ne')).congr_deriv
  rw [rpow_sub Z (1/2) 1,rpow_one]; ring

theorem physical_spinor_solution {p : ℝ} (P : 0<p) (m : ℝ) :
    Solution p m (spinor p m) := by
  intro z Z
  have I:=(hasDerivAt_id' z).const_mul p
  have A:=(upper_order_derivative (mul_pos P Z) (m-1/2)).comp z I
  have B:=(lower_order_derivative (mul_pos P Z) (m+1/2)).comp z I
  have A1 : m-1/2+1=m+1/2:=by ring
  have B1 : m+1/2-1=m-1/2:=by ring
  rw [A1] at A; rw [B1] at B
  constructor
  · unfold spinor; dsimp only
    apply ((sqrt_d Z).fun_mul A).congr_deriv
    simp only [Function.comp_apply]; field_simp [P.ne',Z.ne'] <;> ring
  · unfold spinor; dsimp only
    apply (((sqrt_d Z).fun_mul B).neg).congr_deriv
    simp only [Function.comp_apply]; field_simp [P.ne',Z.ne'] <;> ring

theorem spinor_sign {p z : ℝ} (P : 0<p) (Z : 0<z) (m : ℝ) :
    0<(spinor p m).f z ∧ (spinor p m).g z<0 := by
  constructor
  · unfold spinor; dsimp only; exact mul_pos (rpow_pos_of_pos Z _) (bessel_positive (mul_pos P Z) _)
  · unfold spinor; dsimp only; exact neg_lt_zero.mpr (mul_pos (rpow_pos_of_pos Z _) (bessel_positive (mul_pos P Z) _))

theorem bessel_IR_bound {x : ℝ} (X : 1≤x) (ν : ℝ) :
    bessel ν x≤exp (-x/2)*bessel ν (1/2) := by
  unfold bessel; rw [←integral_const_mul]
  apply integral_mono_ae (kernel_integrable (zero_lt_one.trans_le X) ν) ((kernel_integrable (by norm_num) ν).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  unfold integrand; rw [←mul_assoc,←exp_add]
  apply mul_le_mul_of_nonneg_right (exp_le_exp.mpr _) (cosh_pos _).le
  have H:=one_le_cosh t
  have J:=mul_nonneg (show 0≤x-1/2 by linarith) (sub_nonneg.mpr H)
  nlinarith only [J,X]

theorem radial_IR {p : ℝ} (P : 0<p) (ν : ℝ) :
    Tendsto (fun z:ℝ=>z^(1/2:ℝ)*bessel ν (p*z)) atTop (𝓝 0) := by
  have H:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) (p/2) (half_pos P)).mul_const (bessel ν (1/2))
  rw [zero_mul] at H
  apply squeeze_zero_norm' _ H
  filter_upwards [eventually_gt_atTop (1/p)] with z Z
  have Z0 : 0<z:=(div_pos one_pos P).trans Z
  have W : 1≤p*z:=by linarith only [(div_lt_iff₀ P).mp Z]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg Z0.le _) (bessel_positive (mul_pos P Z0) ν).le)]
  calc _≤z^(1/2:ℝ)*(exp (-(p*z)/2)*bessel ν (1/2)):=mul_le_mul_of_nonneg_left (bessel_IR_bound W ν) (rpow_nonneg Z0.le _)
       _=_ := by rw [show -(p*z)/2= -(p/2)*z by ring]; ring

theorem regular_IR {p : ℝ} (P : 0<p) (m : ℝ) :
    Tendsto (spinor p m).f atTop (𝓝 0) ∧ Tendsto (spinor p m).g atTop (𝓝 0) := by
  refine ⟨radial_IR P (m-1/2),?_⟩
  simpa [spinor] using (radial_IR P (m+1/2)).neg

#print axioms physical_spinor_solution
#print axioms regular_IR
end AdS4CFT3.DistantDiskFLM.DiracBessel
