import AdS4CFT3.HydroNonlinearRNForceChart

/-!
# Nonlinear electric susceptibilities at arbitrary finite bias

The connected cumulant convention is differentiation with respect to
α=βμ at fixed inverse temperature. Exact continuum results are given
through the sixth derivative, with no small-charge expansion and no
assumed hierarchy of connected three-point or four-point inputs.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN

def charge1 (x : ℝ) := x*scaledRadius x
def charge2 (x : ℝ) := scale/6+(scale^2+6*x^2)/(6*disc x)
def charge3 (x : ℝ) := 3*x*(scale^2+2*x^2)/(2*disc x^3)
def charge4 (x : ℝ) := 3*scale^4/(2*disc x^5)
def charge5 (x : ℝ) := -45*scale^4*x/(2*disc x^7)
def charge6 (x : ℝ) := -45*scale^4*(scale^2-18*x^2)/(2*disc x^9)

theorem disc_deriv (x : ℝ) : HasDerivAt disc (3*x/disc x) x := by
  have p:0<scale^2+3*x^2 := by have :=scale_pos; positivity
  have d:=((((hasDerivAt_id' x).fun_pow 2).const_mul 3).const_add (scale^2)).sqrt p.ne'
  apply d.congr_deriv; unfold disc; simp; ring

theorem charge_gradient (x : ℝ) : HasDerivAt reducedMassieu (charge1 x) x := by
  have E:=(((((disc_deriv x).fun_pow 3).const_add (scale^3)).div_const 54).add
    ((((hasDerivAt_id' x).fun_pow 2).const_mul scale).div_const 12))
  apply E.congr_deriv
  unfold charge1 scaledRadius
  field_simp [(disc_pos x).ne']; ring

theorem charge_second (x : ℝ) : HasDerivAt charge1 (charge2 x) x := by
  have H:=((disc_deriv x).const_add scale).div_const 6
  apply ((hasDerivAt_id' x).fun_mul H).congr_deriv
  unfold charge2; field_simp [(disc_pos x).ne']
  ring_nf
  rw [square_disc]
  ring

theorem charge_third (x : ℝ) : HasDerivAt charge2 (charge3 x) x := by
  have N:=(((hasDerivAt_id' x).fun_pow 2).const_mul 6).const_add (scale^2)
  have D:6*disc x≠0 := mul_ne_zero (by norm_num) (disc_pos x).ne'
  apply ((N.fun_div ((disc_deriv x).const_mul 6) D).const_add (scale/6)).congr_deriv
  unfold charge3
  field_simp [(disc_pos x).ne']
  ring_nf
  rw [square_disc]
  ring

theorem charge_fourth (x : ℝ) : HasDerivAt charge3 (charge4 x) x := by
  have X:=hasDerivAt_id' x
  have N:=(X.const_mul 3).fun_mul (((X.fun_pow 2).const_mul 2).const_add (scale^2))
  have D:=((disc_deriv x).fun_pow 3).const_mul 2
  apply (N.fun_div D (mul_ne_zero (by norm_num) (pow_ne_zero _ (disc_pos x).ne'))).congr_deriv
  unfold charge4
  field_simp [(disc_pos x).ne']
  ring_nf
  simp only [show disc x^4=(disc x^2)^2 by ring,square_disc x]
  ring

theorem charge_fifth (x : ℝ) : HasDerivAt charge4 (charge5 x) x := by
  have D:=((disc_deriv x).fun_pow 5).const_mul 2
  apply ((hasDerivAt_const x (3*scale^4)).fun_div D
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (disc_pos x).ne'))).congr_deriv
  unfold charge5; field_simp [(disc_pos x).ne']; ring

theorem charge_sixth (x : ℝ) : HasDerivAt charge5 (charge6 x) x := by
  have N:=(hasDerivAt_id' x).const_mul (-45*scale^4)
  have D:=((disc_deriv x).fun_pow 7).const_mul 2
  apply (N.fun_div D (mul_ne_zero (by norm_num) (pow_ne_zero _ (disc_pos x).ne'))).congr_deriv
  unfold charge6; field_simp [(disc_pos x).ne']
  ring_nf
  simp only [show disc x^8=(disc x^2)^4 by ring,show disc x^6=(disc x^2)^3 by ring,square_disc x]
  ring

/-- The sign reversal at |α|=4π/√18 is absent from the lower even
cumulants. At any fixed β its location is independent of temperature. -/
theorem sixth_sign (x : ℝ) :
    (charge6 x<0 ↔ 18*x^2<scale^2) ∧
    (charge6 x=0 ↔ 18*x^2=scale^2) ∧
    (0<charge6 x ↔ scale^2<18*x^2) := by
  let A:=45*scale^4/(2*disc x^9)
  have ap:0<A := by unfold A; have :=scale_pos; have :=disc_pos x; positivity
  have h:charge6 x=A*(18*x^2-scale^2) := by unfold charge6 A; ring
  simp [h,mul_neg_iff,ap,ap.ne',not_lt_of_gt ap,sub_pos,sub_neg,sub_eq_zero]

theorem charge_signs (x : ℝ) :
    0<charge2 x ∧ 0<charge4 x ∧ (0<charge3 x ↔ 0<x) ∧ (charge5 x<0 ↔ 0<x) := by
  have p:=scale_pos; have h:=disc_pos x
  have n:0<3*(scale^2+2*x^2)/(2*disc x^3) := by positivity
  have m:0<45*scale^4/(2*disc x^7) := by positivity
  refine ⟨by unfold charge2; positivity,by unfold charge4; positivity,?_,?_⟩
  · rw [show charge3 x=(3*(scale^2+2*x^2)/(2*disc x^3))*x by unfold charge3; ring,
      mul_pos_iff_of_pos_left n]
  · rw [show charge5 x= -(45*scale^4/(2*disc x^7)*x) by unfold charge5; ring,Left.neg_neg_iff,
      mul_pos_iff_of_pos_left m]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
