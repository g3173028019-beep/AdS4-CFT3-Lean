import AdS4CFT3.TwistedABJMActualAdmittanceCandidateCertificate
/-! # Explicit square-root shell-density sufficient power rates

At fixed strictly positive clearance d, true sine margin σ,
and physical level k>0, suppose actual shell population
B_N≤B_*√N. The original off-shell inverse coefficient is at
most a_* N for ε≤1/2, and the true nonlinear derivative
variation budget is at most b_* h N. Consequently a radius
h=H/N² and actual residual ε=E/N³ suffice whenever explicit
rank-independent constants obey the two Newton inequalities.
This is a new sufficient large-rank scaling regime, not a
claim that a continuum approximation already attains ε=O(N⁻³).
-/
noncomputable section
open scoped Classical NNReal Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Metric Set
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualUniformAdmittanceInverseFactor(k:ℕ)(B σ:ℝ):ℝ:=
  2*Real.sqrt 2*(2/(k:ℝ)+4*actualShellAdmittanceSumBudget B σ/(k:ℝ)^2)

def actualUniformAdmittanceDerivativeFactor(k:ℕ)(B d:ℝ):ℝ:=
  3*(((k:ℝ)+2*actualShellSlopeSumBudget B d)^2+actualShellChangeSumBudget B 1 d)

theorem actual_shell_admittance_population_scale{B B' σ r:ℝ}(σ0:0<σ)
    (H:B'≤B*r):
    actualShellAdmittanceSumBudget B' σ≤actualShellAdmittanceSumBudget B σ*r:=by
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  unfold actualShellAdmittanceSumBudget
  calc
    _≤4/σ*(B*r/(1-Real.exp (-1))):=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right H den.le) (by positivity)
    _=_:=by ring

theorem actual_shell_slope_population_scale{B B' d r:ℝ}(d0:0<d)(H:B'≤B*r):
    actualShellSlopeSumBudget B' d≤actualShellSlopeSumBudget B d*r:=by
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  unfold actualShellSlopeSumBudget
  calc
    _≤20/d*(B*r/(1-Real.exp (-1))):=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right H den.le) (by positivity)
    _=_:=by ring

theorem actual_shell_change_population_scale{B B' d r h:ℝ}(d0:0<d)(h0:0≤h)(H:B'≤B*r):
    actualShellChangeSumBudget B' h d≤h*actualShellChangeSumBudget B 1 d*r:=by
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  unfold actualShellChangeSumBudget
  calc
    _≤64*h/d^2*(B*r/(1-Real.exp (-1))):=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right H den.le) (by positivity)
    _=_:=by ring

theorem actual_admittance_square_root_density_inverse_scale(hN:0<N)
    (k:ℕ){B B' σ ε:ℝ}(B0:0≤B)(B'0:0≤B')(σ0:0<σ)(εhalf:ε≤1/2)
    (H:B'≤B*Real.sqrt N):
    actualChiralAdmittanceResidualConstant N k B' σ ε≤
      actualUniformAdmittanceInverseFactor k B σ*(N:ℝ):=by
  let r:=Real.sqrt (N:ℝ)
  let M:=actualShellAdmittanceSumBudget B σ
  let M':=actualShellAdmittanceSumBudget B' σ
  have N1:1≤(N:ℝ):=by exact_mod_cast (show 1≤N by omega)
  have r0:0≤r:=Real.sqrt_nonneg _
  have r1:1≤r:=(Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by norm_num;exact_mod_cast N1)
  have r2:r^2=(N:ℝ):=Real.sq_sqrt (Nat.cast_nonneg _)
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  have M0:0≤M:=by unfold M actualShellAdmittanceSumBudget;positivity
  have M'0:0≤M':=by unfold M' actualShellAdmittanceSumBudget;positivity
  have E:M'≤M*r:=actual_shell_admittance_population_scale σ0 H
  let F:=2/(k:ℝ)+4*M/(k:ℝ)^2
  have F0:0≤F:=by dsimp [F];positivity
  have A:2/(k:ℝ)+4*M'/(k:ℝ)^2≤F*r:=by
    calc
      _≤2/(k:ℝ)+4*(M*r)/(k:ℝ)^2:=add_le_add le_rfl
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left E (by norm_num)) (sq_nonneg _))
      _≤(2/(k:ℝ))*r+4*(M*r)/(k:ℝ)^2:=add_le_add
        (le_mul_of_one_le_right (by positivity) r1) le_rfl
      _=_:=by dsimp [F];ring
  have ep:0<1-ε:=by linarith
  have A'0:0≤2/(k:ℝ)+4*M'/(k:ℝ)^2:=by positivity
  unfold actualChiralAdmittanceResidualConstant actualUniformAdmittanceInverseFactor
  change Real.sqrt (2*(N:ℝ))*(2/(k:ℝ)+4*M'/(k:ℝ)^2)/(1-ε)≤2*Real.sqrt 2*F*(N:ℝ)
  rw [Real.sqrt_mul (by norm_num:0≤(2:ℝ))]
  change Real.sqrt 2*r*(2/(k:ℝ)+4*M'/(k:ℝ)^2)/(1-ε)≤_
  calc
    _≤Real.sqrt 2*r*(F*r)/(1-ε):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left A (by positivity)) ep.le
    _≤Real.sqrt 2*r*(F*r)/(1/2):=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _=_:=by rw [←r2];ring

theorem actual_admittance_square_root_density_derivative_scale(hN:0<N)(k:ℕ)
    {B B' d h ε:ℝ}(B0:0≤B)(B'0:0≤B')(d0:0<d)(h0:0≤h)(ε0:0≤ε)(εhalf:ε≤1/2)
    (H:B'≤B*Real.sqrt N):
    2*(1+ε)*h*((k:ℝ)+2*actualShellSlopeSumBudget B' d)^2+2*(1+ε)*actualShellChangeSumBudget B' h d≤
      actualUniformAdmittanceDerivativeFactor k B d*h*(N:ℝ):=by
  let r:=Real.sqrt (N:ℝ)
  let S:=actualShellSlopeSumBudget B d
  let S':=actualShellSlopeSumBudget B' d
  let T:=actualShellChangeSumBudget B 1 d
  let T':=actualShellChangeSumBudget B' h d
  have N1:1≤(N:ℝ):=by exact_mod_cast (show 1≤N by omega)
  have r0:0≤r:=Real.sqrt_nonneg _
  have r1:1≤r:=(Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by norm_num;exact_mod_cast N1)
  have r2:r^2=(N:ℝ):=Real.sq_sqrt (Nat.cast_nonneg _)
  have rN:r≤(N:ℝ):=by nlinarith [mul_nonneg r0 (sub_nonneg.mpr r1)]
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  have S0:0≤S:=by unfold S actualShellSlopeSumBudget;positivity
  have S'0:0≤S':=by unfold S' actualShellSlopeSumBudget;positivity
  have T0:0≤T:=by unfold T actualShellChangeSumBudget;positivity
  have T'0:0≤T':=by unfold T' actualShellChangeSumBudget;positivity
  have SB:S'≤S*r:=actual_shell_slope_population_scale d0 H
  have TB:T'≤h*T*r:=actual_shell_change_population_scale d0 h0 H
  let F:ℝ:=(k:ℝ)+2*S
  have F0:0≤F:=by dsimp [F];positivity
  have F':(k:ℝ)+2*S'≤F*r:=by
    calc
      _≤(k:ℝ)+2*(S*r):=add_le_add le_rfl (mul_le_mul_of_nonneg_left SB (by norm_num))
      _≤(k:ℝ)*r+2*(S*r):=add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) r1) le_rfl
      _=_:=by dsimp [F];ring
  have A:2*(1+ε)≤3:=by linarith
  change 2*(1+ε)*h*((k:ℝ)+2*S')^2+2*(1+ε)*T'≤3*(F^2+T)*h*(N:ℝ)
  calc
    _≤3*h*(F*r)^2+3*(h*T*r):=add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_right A h0) (pow_le_pow_left₀ (by positivity) F' 2) (by positivity) (by positivity))
      (mul_le_mul A TB T'0 (by norm_num))
    _≤3*h*(F*r)^2+3*(h*T*(N:ℝ)):=add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rN (by positivity)) (by norm_num))
    _=_:=by rw [mul_pow,r2];ring

theorem actual_admittance_square_root_density_gronwall(hN:0<N)(k:ℕ)
    {B B' d h:ℝ}(B0:0≤B)(d0:0<d)(h0:0≤h)
    (H:B'≤B*Real.sqrt N):
    h*((k:ℝ)+2*actualShellSlopeSumBudget B' d)≤
      h*((k:ℝ)+2*actualShellSlopeSumBudget B d)*Real.sqrt N:=by
  have r1:1≤Real.sqrt (N:ℝ):=(Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    (by norm_num;exact_mod_cast (show 1≤N by omega))
  have E:=actual_shell_slope_population_scale d0 H
  calc
    _≤h*((k:ℝ)+2*(actualShellSlopeSumBudget B d*Real.sqrt N)):=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left E (by norm_num))) h0
    _≤h*((k:ℝ)*Real.sqrt N+2*(actualShellSlopeSumBudget B d*Real.sqrt N)):=
      mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) r1) le_rfl) h0
    _=_:=by ring

#print axioms actual_admittance_square_root_density_inverse_scale
#print axioms actual_admittance_square_root_density_derivative_scale
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
