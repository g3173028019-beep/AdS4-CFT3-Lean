import AdS4CFT3.TwistedABJMReducedCollisionPolynomials
/-! # Uniform radius bound for the actual scalar collision candidates
For unit chemical fugacities, unit ζ and unit topological twist,
each of the four true cleared linear matter factors at radius R≥2
has norm between R/2 and 3R/2. At a root of either cleared
one-variable row polynomial, equality of norms thus implies
R^k≤81. At positive integer level this gives the uniform
bound R≤81 for both nodes, independent of the angle and level.
No matter regularity or simplicity of the polynomial root
is needed for this compactness estimate. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Polynomial

theorem unit_linear_factor_bound {a b r:ℂ}(ha:‖a‖=1)(hb:‖b‖=1)(hr:2≤‖r‖):
    ‖r‖/2≤‖a*r-b‖∧‖a*r-b‖≤3*‖r‖/2:=by
  have L:=norm_sub_norm_le (a*r) b
  have H:=norm_sub_le (a*r) b
  rw [norm_mul,ha,one_mul,hb] at L H
  exact ⟨by linarith,by linarith⟩

theorem unit_linear_factor_reverse_bound {a b r:ℂ}(ha:‖a‖=1)(hb:‖b‖=1)(hr:2≤‖r‖):
    ‖r‖/2≤‖b-a*r‖∧‖b-a*r‖≤3*‖r‖/2:=by
  rw [norm_sub_rev]
  exact unit_linear_factor_bound ha hb hr

theorem four_factor_product_bounds (r:ℝ)(hp:0≤r)(a b c d:ℂ)
    (A:r/2≤‖a‖∧‖a‖≤3*r/2)(B:r/2≤‖b‖∧‖b‖≤3*r/2)
    (C:r/2≤‖c‖∧‖c‖≤3*r/2)(D:r/2≤‖d‖∧‖d‖≤3*r/2):
    (r/2)^4≤‖(a*b)*(c*d)‖∧‖(a*b)*(c*d)‖≤(3*r/2)^4:=by
  simp only [norm_mul]
  constructor
  · calc
      _=(r/2*(r/2))*(r/2*(r/2)):=by ring
      _≤_:=mul_le_mul
        (mul_le_mul A.1 B.1 (by positivity) (norm_nonneg _))
        (mul_le_mul C.1 D.1 (by positivity) (norm_nonneg _)) (by positivity) (by positivity)
  · calc
      _≤(3*r/2*(3*r/2))*(3*r/2*(3*r/2)):=mul_le_mul
        (mul_le_mul A.2 B.2 (norm_nonneg _) (by positivity))
        (mul_le_mul C.2 D.2 (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _=_:=by ring

theorem collisionDen_unit_bounds(Y:Flavors)(ζ r:ℂ)
    (U:∀a,‖Y a‖=1)(uζ:‖ζ‖=1)(hr:2≤‖r‖):
    ((‖r‖/2)^4≤‖(lowerCollisionRowDen Y ζ).eval r‖∧
      ‖(lowerCollisionRowDen Y ζ).eval r‖≤(3*‖r‖/2)^4)∧
    ((‖r‖/2)^4≤‖(upperCollisionRowDen Y ζ).eval r‖∧
      ‖(upperCollisionRowDen Y ζ).eval r‖≤(3*‖r‖/2)^4):=by
  have unit(a:Fin 4):‖Y a*ζ‖=1:=by rw [norm_mul,U,uζ,one_mul]
  constructor
  · unfold lowerCollisionRowDen inverseNumPolynomial ratioDenPolynomial
    simp only [eval_mul,eval_sub,eval_X,eval_C]
    exact four_factor_product_bounds ‖r‖ (norm_nonneg _) _ _ _ _
      (by simpa only [one_mul] using unit_linear_factor_bound (a:=1) (r:=r) (by simp) (unit 2) hr)
      (by simpa only [one_mul] using unit_linear_factor_bound (a:=1) (r:=r) (by simp) (unit 3) hr)
      (by simpa only [one_mul] using unit_linear_factor_reverse_bound (a:=1) (r:=r) (by simp) (U 0) hr)
      (by simpa only [one_mul] using unit_linear_factor_reverse_bound (a:=1) (r:=r) (by simp) (U 1) hr)
  · unfold upperCollisionRowDen inverseDenPolynomial ratioNumPolynomial
    simp only [eval_mul,eval_sub,eval_X,eval_C,eval_one]
    exact four_factor_product_bounds ‖r‖ (norm_nonneg _) _ _ _ _
      (unit_linear_factor_reverse_bound (r:=r) (U 2) (by simp) hr)
      (unit_linear_factor_reverse_bound (r:=r) (U 3) (by simp) hr)
      (unit_linear_factor_bound (U 0) uζ hr)
      (unit_linear_factor_bound (U 1) uζ hr)

theorem bounded_power_from_four_factors {R A B:ℝ}{k:ℕ}
    (hk:0<k)(hr:2≤R)(H1:(R/2)^4≤A)(H2:B≤(3*R/2)^4)
    (Eq:R^k*A=B):R≤81:=by
  have rp:0<R:=by linarith
  have H:R^k*(R/2)^4≤(3*R/2)^4:=
    (mul_le_mul_of_nonneg_left H1 (pow_nonneg rp.le _)).trans (Eq.symm ▸ H2)
  have K:R^k*R^4≤81*R^4:=by
    convert mul_le_mul_of_nonneg_left H (show (0:ℝ)≤16 by norm_num) using 1 <;> ring
  have D:R^k≤81:=le_of_mul_le_mul_right K (pow_pos rp _)
  have E:R≤R^k:=by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith:1≤R) hk
  exact E.trans D

theorem lower_collision_polynomial_uniform_root_bound {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}
    (U:∀a,‖Y a‖=1)(ut:‖τ‖=1){ζ r:ℂ}(uz:‖ζ‖=1)
    (Z:(lowerCollisionRowPolynomial k τ Y ζ).eval r=0):‖r‖≤81:=by
  by_cases hr:2≤‖r‖
  · obtain ⟨L,H⟩:=collisionDen_unit_bounds Y ζ r U uz hr
    have E:τ*r^k*(upperCollisionRowDen Y ζ).eval r=(lowerCollisionRowDen Y ζ).eval r:=by
      apply sub_eq_zero.mp
      simpa only [lowerCollisionRowPolynomial,eval_sub,eval_mul,eval_C,eval_pow,eval_X] using Z
    have C:=congrArg norm E
    rw [norm_mul,norm_mul,ut,one_mul,norm_pow] at C
    exact bounded_power_from_four_factors hk hr H.1 L.2 C
  · linarith

theorem upper_collision_polynomial_uniform_root_bound {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}
    (U:∀a,‖Y a‖=1)(ut:‖τ‖=1){ζ r:ℂ}(uz:‖ζ‖=1)
    (Z:(upperCollisionRowPolynomial k τ Y ζ).eval r=0):‖r‖≤81:=by
  by_cases hr:2≤‖r‖
  · obtain ⟨L,H⟩:=collisionDen_unit_bounds Y ζ r U uz hr
    have E:τ*r^k*(lowerCollisionRowDen Y ζ).eval r=(upperCollisionRowDen Y ζ).eval r:=by
      apply sub_eq_zero.mp
      simpa only [upperCollisionRowPolynomial,eval_sub,eval_mul,eval_C,eval_pow,eval_X] using Z
    have C:=congrArg norm E
    rw [norm_mul,norm_mul,ut,one_mul,norm_pow] at C
    exact bounded_power_from_four_factors hk hr L.1 H.2 C
  · linarith

#print axioms lower_collision_polynomial_uniform_root_bound
#print axioms upper_collision_polynomial_uniform_root_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
