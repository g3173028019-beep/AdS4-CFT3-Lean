import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Fefferman–Graham chart for a planar charged AdS₄ black brane, to first order

In Schwarzschild radial coordinate Z the blackening factor is
1+η(−mZ³+qZ⁴). We pull the actual metric back by
Z=z(1+ηh(z)), and differentiate the radial, temporal and horizontal
components at η=0. The chart need only be FG to this order.
The mass is independent normalizable graviton data; q counts
the quadratic electric perturbation, not electric amplitude itself.
-/
noncomputable section
open Real
namespace AdS4CFT3.BulkDiskModular.RN

def perturb (m q z : ℝ) := -m*z^3+q*z^4
def shift (m q z : ℝ) := -m*z^3/6+q*z^4/8
def shiftD (m q z : ℝ) := -m*z^2/2+q*z^3/2
def zeta (m q η z : ℝ) := z*(1+η*shift m q z)
def jac (m q η z : ℝ) := (1+η*(shift m q z+z*shiftD m q z))
def lapse (m q z η : ℝ) := 1+η*perturb m q (zeta m q η z)
def horizontal (m q z η : ℝ) := ((1+η*shift m q z)^2)⁻¹
def temporal (m q z η : ℝ) := horizontal m q z η*lapse m q z η
def radial (m q z η : ℝ) := horizontal m q z η*(jac m q η z)^2/lapse m q z η

def spatialJet (m q z : ℝ) := m*z^3/3-q*z^4/4
def timeJet (m q z : ℝ) := -2*m*z^3/3+3*q*z^4/4

theorem chart_boundary (m q η : ℝ) : zeta m q η 0=0 ∧ jac m q η 0=1 := by simp [zeta,jac,shift]
theorem shift_slope (m q z : ℝ) : HasDerivAt (shift m q) (shiftD m q z) z := by
  have I:=hasDerivAt_id' z
  apply ((((I.fun_pow 3).const_mul (-m)).div_const 6).fun_add (((I.fun_pow 4).const_mul q).div_const 8)).congr_deriv
  unfold shiftD; ring

theorem chart_jacobian (m q η z : ℝ) : HasDerivAt (zeta m q η) (jac m q η z) z := by
  apply ((hasDerivAt_id' z).fun_mul (((shift_slope m q z).const_mul η).const_add 1)).congr_deriv
  unfold jac; ring

theorem true_horizontal {z : ℝ} (Z : 0<z) (m q η : ℝ) :
    (z/zeta m q η z)^2=horizontal m q z η := by
  unfold zeta horizontal; rw [div_mul_eq_div_div,div_self Z.ne']; simp [div_pow]

theorem true_radial {z : ℝ} (Z : 0<z) (m q η : ℝ) :
    (z/zeta m q η z)^2*(deriv (zeta m q η) z)^2/(1+η*perturb m q (zeta m q η z))=radial m q z η := by
  rw [true_horizontal Z,(chart_jacobian m q η z).deriv]; rfl

theorem chart_slope (m q z : ℝ) : HasDerivAt (fun η=>zeta m q η z) (z*shift m q z) 0 := by
  apply ((((hasDerivAt_id' (0:ℝ)).mul_const (shift m q z)).const_add 1).const_mul z).congr_deriv; ring

theorem lapse_jet (m q z : ℝ) : HasDerivAt (lapse m q z) (perturb m q z) 0 := by
  have S:=chart_slope m q z
  have P:=((S.fun_pow 3).const_mul (-m)).fun_add ((S.fun_pow 4).const_mul q)
  apply (((hasDerivAt_id' (0:ℝ)).fun_mul P).const_add 1).congr_deriv
  simp [perturb,zeta]

theorem horizontal_jet (m q z : ℝ) : HasDerivAt (horizontal m q z) (spatialJet m q z) 0 := by
  have S:=((hasDerivAt_id' (0:ℝ)).mul_const (shift m q z)).const_add 1
  apply ((S.fun_pow 2).inv (by norm_num)).congr_deriv
  simp [shift,spatialJet]; ring

theorem temporal_jet (m q z : ℝ) : HasDerivAt (temporal m q z) (timeJet m q z) 0 := by
  apply ((horizontal_jet m q z).fun_mul (lapse_jet m q z)).congr_deriv
  simp [horizontal,lapse,timeJet,spatialJet,perturb]; ring

theorem radial_jet (m q z : ℝ) : HasDerivAt (radial m q z) 0 0 := by
  let d:=shift m q z+z*shiftD m q z
  have J : HasDerivAt (fun η=>jac m q η z) d 0 := by
    simpa [jac,d] using (((hasDerivAt_id' (0:ℝ)).mul_const d).const_add 1)
  apply (((horizontal_jet m q z).fun_mul (J.fun_pow 2)).fun_div (lapse_jet m q z) (by simp [lapse])).congr_deriv
  simp [horizontal,jac,lapse,spatialJet,perturb,d,shift,shiftD]; ring

theorem FG_ward (m q z : ℝ) :
    -(-2*m/3)+2*(-m/3)=0 ∧
    timeJet m q z+2*spatialJet m q z=q*z^4/4 := by unfold timeJet spatialJet; constructor <;> ring

#print axioms chart_jacobian
#print axioms horizontal_jet
#print axioms temporal_jet
#print axioms radial_jet
end AdS4CFT3.BulkDiskModular.RN
