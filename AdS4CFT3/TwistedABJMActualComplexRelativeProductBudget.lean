import AdS4CFT3.TwistedABJMActualRowRelativePerturbation
/-! # Complex relative inverse, integer-power and product budgets

To transfer the actual signed orbital weight rather than just its
log modulus, control complete complex relative factors. Inversion
near one costs at most a factor two if ||z−1||≤q≤1/2.
An arbitrary integral exponent m then has relative error
≤(1+2q)^|m|−1, including negative magnetic exponents.
This elementary bound preserves the complex phase; it will be
applied to actual gauge and Ramond ratios, not arbitrary weights.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem complex_relative_inverse_deviation{z:ℂ}{q:ℝ}(qhalf:q≤1/2)(Q:‖z-1‖≤q):
    z≠0∧‖z⁻¹-1‖≤2*q:=by
  have q0:0≤q:=(norm_nonneg _).trans Q
  have L:1-q≤‖z‖:=by
    have P:1≤‖1-z‖+‖z‖:=by simpa only [sub_add_cancel,norm_one] using norm_add_le (1-z) z
    rw [norm_sub_rev] at P
    linarith
  have Z:0<‖z‖:=by linarith
  have nz:z≠0:=norm_pos_iff.mp Z
  refine ⟨nz,?_⟩
  rw [show z⁻¹-1=(1-z)/z by field_simp [nz],norm_div,norm_sub_rev,div_le_iff₀ Z]
  nlinarith [mul_nonneg q0 (show 0≤‖z‖-1/2 by linarith)]

theorem complex_relative_nat_power_deviation(z:ℂ){q:ℝ}(q0:0≤q)(Q:‖z-1‖≤q)(m:ℕ):
    ‖z^m-1‖≤(1+q)^m-1:=by
  have E:=relative_finite_product_deviation (range m) (fun _=>z) q0 (fun _ _=>Q)
  simpa using E

theorem complex_relative_integer_power_deviation(z:ℂ){q:ℝ}(qhalf:q≤1/2)(Q:‖z-1‖≤q)(m:ℤ):
    ‖z^m-1‖≤(1+2*q)^m.natAbs-1:=by
  have q0:0≤q:=(norm_nonneg _).trans Q
  cases m with
  | ofNat m =>
    change ‖z^(m:ℤ)-1‖≤(1+2*q)^m-1
    rw [zpow_natCast]
    exact complex_relative_nat_power_deviation z (by positivity) (Q.trans (by linarith)) m
  | negSucc m =>
    have V:=complex_relative_inverse_deviation qhalf Q
    rw [Int.natAbs_negSucc,zpow_negSucc,←inv_pow]
    exact complex_relative_nat_power_deviation z⁻¹ (by positivity) V.2 (m+1)

theorem complex_relative_quotient_deviation{x y:ℂ}{a b:ℝ}
    (a0:0≤a)(bhalf:b≤1/2)(X:‖x-1‖≤a)(Y:‖y-1‖≤b):
    ‖x/y-1‖≤(1+a)*(1+2*b)-1:=by
  have b0:0≤b:=(norm_nonneg _).trans Y
  rw [div_eq_mul_inv]
  exact relative_product_deviation a0 (by positivity) X (complex_relative_inverse_deviation bhalf Y).2

theorem complex_finite_product_ratio {I:Type*}(s:Finset I)(x y:I→ℂ)
    {q:ℝ}(q0:0≤q)(Q:∀i∈s,‖x i/y i-1‖≤q):
    ‖(∏i∈s,x i)/(∏i∈s,y i)-1‖≤(1+q)^s.card-1:=by
  rw [←Finset.prod_div_distrib]
  exact relative_finite_product_deviation s _ q0 Q

theorem complex_finite_integer_product_deviation {I:Type*}(s:Finset I)(x:I→ℂ)(e:I→ℤ)
    {q:ℝ}(qhalf:q≤1/2)(q0:0≤q)(Q:∀i∈s,‖x i-1‖≤q):
    ‖(∏i∈s,x i^(e i))-1‖≤(1+2*q)^(∑i∈s,(e i).natAbs)-1:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s ni ih=>
    have X:=complex_relative_integer_power_deviation (x i) qhalf (Q i (mem_insert_self _ _)) (e i)
    have Y:=ih (fun j hj=>Q j (mem_insert_of_mem hj))
    have P:1≤1+2*q:=by linarith
    have a0:0≤(1+2*q)^(e i).natAbs-1:=sub_nonneg.mpr (one_le_pow₀ P)
    have b0:0≤(1+2*q)^(∑j∈s,(e j).natAbs)-1:=sub_nonneg.mpr (one_le_pow₀ P)
    rw [prod_insert ni,sum_insert ni,pow_add]
    exact (relative_product_deviation a0 b0 X Y).trans_eq (by ring)

#print axioms complex_relative_integer_power_deviation
#print axioms complex_finite_integer_product_deviation
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
