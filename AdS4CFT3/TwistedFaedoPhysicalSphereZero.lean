import AdS4CFT3.TwistedFaedoEquationFortyNine
/-! # Unique regular physical cancellation on the published one-parameter slice
At y=i the complete sum was independently obtained from the original
finite BAEs. Here we analyze the paper's closed Eq.(49) away from it:
the two terms cannot cancel elsewhere in the regular physical arc,
for any integer flux n. This analyzes the formula, and does not assert
a new independent classification at arbitrary fugacity.
-/
noncomputable section
namespace AdS4CFT3.Twisted.FaedoSphere
open Complex Real Set

def regular49 (y:ℂ) : Prop := y≠0 ∧ 1-y≠0 ∧ 1+y≠0 ∧ 1+y+y^2≠0 ∧
  1+sixthPlus*y^2≠0 ∧ 1+sixthMinus*y^2≠0

theorem unit_phase_separation (z:ℂ):
    ‖1+sixthPlus*z‖^2-‖1+sixthMinus*z‖^2= -2*Real.sqrt 3*z.im := by
  rw [Complex.sq_norm,Complex.sq_norm];simp [normSq_apply,sixthPlus,sixthMinus,div_eq_mul_inv,mul_re,mul_im];ring

theorem possible_zero_on_axes {y:ℂ} (reg:regular49 y) (n:ℤ) (zero:published49 y n=0):
    (y^2).im=0 := by
  obtain ⟨yn,a,b,c,p,m⟩:=reg
  let D:ℂ:=((Real.sqrt 3:ℝ):ℂ)*(1-y)^4*(1+y)^2
  have dn:D≠0:=mul_ne_zero (mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (show 0<(3:ℝ) by norm_num)).ne') (pow_ne_zero _ a)) (pow_ne_zero _ b)
  let N:=3-6*n
  have n0:N≠0:=by dsimp [N];omega
  let L:=1+sixthPlus*y^2;let R:=1+sixthMinus*y^2
  have pref:(-1:ℂ)^(n+1)*I/D*y^(9*n-1)/(1+y+y^2)^(3*n-1)≠0:=
    div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) I_ne_zero) dn) (zpow_ne_zero _ yn)) (zpow_ne_zero _ c)
  have Z:L^N=R^N:=sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left pref)
  have e:=congrArg (fun z:ℂ=>Real.log ‖z‖) Z
  simp only [norm_zpow,Real.log_zpow] at e
  have t:=mul_left_cancel₀ (show (N:ℝ)≠0 by exact_mod_cast n0) e
  have E:‖L‖=‖R‖:=Real.log_injOn_pos (norm_pos_iff.mpr p) (norm_pos_iff.mpr m) t
  have K:=unit_phase_separation (y^2)
  change ‖L‖^2-‖R‖^2= _ at K;rw [E,sub_self] at K
  have root:Real.sqrt 3≠0:=(Real.sqrt_pos.mpr (by norm_num:0<(3:ℝ))).ne'
  exact (mul_eq_zero.mp K.symm).resolve_left (mul_ne_zero (by norm_num) root)

theorem unique_regular_physical_zero {θ:ℝ} (lo:0<θ) (hi:θ<2*Real.pi/3)
    (n:ℤ) (reg:regular49 (Complex.exp ((θ:ℂ)*I))) :
    published49 (Complex.exp ((θ:ℂ)*I)) n=0 ↔ θ=Real.pi/2 := by
  have ph:Complex.exp ((θ:ℂ)*I)=(Real.cos θ:ℂ)+(Real.sin θ:ℂ)*I:=by
    rw [Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  constructor
  · intro zero;have s:=possible_zero_on_axes reg n zero
    rw [ph] at s
    have e:2*Real.sin θ*Real.cos θ=0:=by
      norm_num [pow_two,Complex.mul_im,Complex.mul_re] at s
      rw [←Complex.ofReal_cos,←Complex.ofReal_sin] at s;simp only [Complex.ofReal_re] at s
      linear_combination s
    have hp:θ<Real.pi:=by linarith only [hi,Real.pi_pos]
    have c:Real.cos θ=0:=(mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) (Real.sin_pos_of_pos_of_lt_pi lo hp).ne')
    exact Real.strictAntiOn_cos.injOn ⟨lo.le,hp.le⟩ ⟨by positivity,by linarith only [Real.pi_pos]⟩
      (c.trans Real.cos_pi_div_two.symm)
  · intro eq;rw [ph,eq,Real.cos_pi_div_two,Real.sin_pi_div_two];simp [published49_symmetric_fixture]

#print axioms unique_regular_physical_zero
end AdS4CFT3.Twisted.FaedoSphere
