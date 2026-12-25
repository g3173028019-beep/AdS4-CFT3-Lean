import AdS4CFT3.DistantDiskFLMModularIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Gamma normalization and the AdS₄ scalar mutual-information coefficients

The scalar replica/OPE coefficient is recovered without fixing the
operator dimension to an integer. Specializing only after evaluating
the actual modular integral keeps the alternate and ordinary Δ=1,2
quantizations of m²L²=−2, and the BF double-root Δ=3/2, distinct.
The result is per lowest real primary; degeneracy multiplies it.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval Nat
namespace AdS4CFT3.DistantDiskFLM

theorem real_euler_beta {d : ℝ} (D : 0≤d) :
    betaValue d=(Gamma (2*d+1))^2/Gamma (4*d+2) := by
  let a:=2*d+1
  have E : ((betaValue d:ℝ):ℂ)=Complex.betaIntegral (a:ℂ) (a:ℂ) := by
    unfold betaValue primitive Complex.betaIntegral; rw [←intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    have k : (a:ℂ)-1=((2*d:ℝ):ℂ) := by unfold a; push_cast; ring
    rw [k]; change (((t*(1-t))^(2*d):ℝ):ℂ)=(t:ℂ)^((2*d:ℝ):ℂ)*(1-(t:ℂ))^((2*d:ℝ):ℂ)
    rw [mul_rpow ht.1.le (sub_nonneg.mpr ht.2.le),Complex.ofReal_mul,
      Complex.ofReal_cpow ht.1.le,Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
    push_cast <;> rfl
  have S : 0<(a:ℂ).re := by change 0<2*d+1; linarith
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ S S,←Complex.ofReal_add] at E
  have Q:a+a=4*d+2 := by unfold a; ring
  rw [Q,Complex.Gamma_ofReal,Complex.Gamma_ofReal] at E
  apply Complex.ofReal_injective; push_cast; simpa only [pow_two] using E

theorem gamma_formula {d : ℝ} (D : 0≤d) :
    coefficient d=sqrt π*Gamma (2*d+1)/(4*Gamma (2*d+3/2)) := by
  let s:=2*d+1
  have s0 : 0<s := by unfold s; linarith
  have S:=Gamma_mul_Gamma_add_half_of_pos s0
  have pw : (4:ℝ)^(2*d)*2^(1-2*s)=1/2 := by
    rw [show (4:ℝ)=(2:ℝ)^(2:ℝ) by norm_num [rpow_two],←rpow_mul (by norm_num : 0≤(2:ℝ)),←rpow_add two_pos]
    rw [show 2*(2*d)+(1-2*s)= -1 by unfold s; ring,rpow_neg_one]; norm_num
  have dup : (4:ℝ)^(2*d)*(Gamma s*Gamma (s+1/2))=Gamma (2*s)*sqrt π/2 := by
    rw [S]
    calc _=((4:ℝ)^(2*d)*2^(1-2*s))*(Gamma (2*s)*sqrt π) := by ring
         _=_ := by rw [pw]; ring
  rw [scalar_coefficient D,real_euler_beta D,show 4*d+2=2*s by unfold s; ring,
    show 2*d+3/2=s+1/2 by unfold s; ring]
  change (4:ℝ)^(2*d)/2*(Gamma s^2/Gamma (2*s))=sqrt π*Gamma s/(4*Gamma (s+1/2))
  field_simp [(Gamma_pos_of_pos (mul_pos two_pos s0)).ne',(Gamma_pos_of_pos (show 0<s+1/2 by linarith only [s0])).ne']
  rw [show (2*s+1)/2=s+1/2 by ring]; linarith only [dup]

theorem coefficient_positive {d : ℝ} (D : 0≤d) : 0<coefficient d := by
  rw [gamma_formula D]
  exact div_pos (mul_pos (sqrt_pos.mpr pi_pos) (Gamma_pos_of_pos (by linarith only [D]))) (mul_pos (by norm_num) (Gamma_pos_of_pos (by linarith only [D])))

theorem half_integer_values (k : ℕ) :
    coefficient ((k:ℝ)/2)=(4:ℝ)^k/2*((k.factorial:ℝ)^2/((2*k+1).factorial:ℝ)) := by
  have D : 0≤(k:ℝ)/2 := by positivity
  rw [scalar_coefficient D,real_euler_beta D,show 2*((k:ℝ)/2)=(k:ℝ) by ring,Real.rpow_natCast,
    show 4*((k:ℝ)/2)+2=((2*k+1:ℕ):ℝ)+1 by push_cast; ring,
    Gamma_nat_eq_factorial,Gamma_nat_eq_factorial]

theorem m2_minus_two : coefficient 1=4/15 ∧ coefficient 2=64/315 := by
  constructor
  · have H:=half_integer_values 2; norm_num [Nat.factorial] at H; exact H
  · have H:=half_integer_values 4; norm_num [Nat.factorial] at H; exact H

theorem bf_and_unitarity : coefficient (3/2)=8/35 ∧ coefficient (1/2)=1/3 := by
  constructor
  · have H:=half_integer_values 3; norm_num [Nat.factorial] at H; exact H
  · have H:=half_integer_values 1; norm_num [Nat.factorial] at H; exact H

#print axioms gamma_formula
#print axioms m2_minus_two
end AdS4CFT3.DistantDiskFLM
