import AdS4CFT3.DiskQESAngularExactWeakAreaForceVector
import AdS4CFT3.DiskQESAngularCubicPhysicalEnergyLipschitz

/-!
# Uniform cubic expansion remainder of the genuine exact area force
The physical area-force damping is (1+y)^(-1/2), y≥0.
Its exact remainder after 1-y/2 is positive and bounded
by 3y²/8, proved by rationalization. For a genuine bounded
leading weighted gradient, the exact nonlinear area force
on the single leading amplitude line differs from its
linear plus cubic geometric source by a uniform fifth
order bound. No claim is made for arbitrary L² second or
third perturbative gradient corrections; those require
additional justified weighted integrability.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular

theorem exact_area_damping_cubic_remainder {y : ℝ} (Y : 0≤y):
    0≤(sqrt (1+y))⁻¹-1+y/2 ∧ (sqrt (1+y))⁻¹-1+y/2≤3*y^2/8 := by
  let s:=sqrt (1+y)
  have S:1≤s:=by
    unfold s
    exact (show (1:ℝ)=sqrt 1 from sqrt_one.symm).le.trans (sqrt_le_sqrt (le_add_of_nonneg_right Y))
  have S0:0<s:=zero_lt_one.trans_le S
  have S2:s^2=1+y:=sq_sqrt (by linarith)
  have T:0<s+1:=by linarith
  have E:s⁻¹-1+y/2=y^2*(s+2)/(2*s*(s+1)^2):=by
    have H:y=s^2-1:=by linarith
    rw [H]
    field_simp [S0.ne',T.ne'] <;>ring
  change 0≤s⁻¹-1+y/2 ∧ s⁻¹-1+y/2≤3*y^2/8
  rw [E]
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0<2*s*(s+1)^2)).mpr
    have C:s+2≤3*s:=by linarith
    have D:4≤(s+1)^2:=by nlinarith only [sq_nonneg (s-1),S]
    have X:=mul_le_mul_of_nonneg_left C (sq_nonneg y)
    have Z:=mul_le_mul_of_nonneg_left D (by positivity : 0≤3*y^2*s)
    nlinarith only [X,Z]

theorem actual_area_force_leading_component_remainder {B t r a eps : ℝ}
    (B0 : 0≤B) (T : 0≤t) (T1 : t≤1) (P : pairJacobiQuad r a≤B):
    |eps*r*(sqrt (1+eps^2*t^2*(r^2+a^2)))⁻¹-eps*r+eps^3*t^2*pairJacobiQuad r a*r|≤
      (3/2)* |eps|^5*B^2* |r| := by
  let y:=eps^2*t^2*(r^2+a^2)
  have Y:0≤y:=by unfold y;positivity
  have L:y≤2*eps^2*B:=by
    have E:r^2+a^2≤2*B:=by unfold pairJacobiQuad at P;linarith
    have Q: t^2*(r^2+a^2)≤2*B:=(mul_le_mul (pow_le_one₀ T T1) E (by positivity) zero_le_one).trans_eq (by ring)
    unfold y
    nlinarith only [mul_le_mul_of_nonneg_left Q (sq_nonneg eps)]
  have C:y^2≤(2*eps^2*B)^2:=(sq_le_sq₀ Y (by positivity)).mpr L
  have E:eps*r*(sqrt (1+eps^2*t^2*(r^2+a^2)))⁻¹-eps*r+eps^3*t^2*pairJacobiQuad r a*r=
      eps*r*((sqrt (1+y))⁻¹-1+y/2):=by unfold y pairJacobiQuad;ring
  rw [E,abs_mul,abs_mul,abs_of_nonneg (exact_area_damping_cubic_remainder Y).1]
  apply (mul_le_mul_of_nonneg_left (exact_area_damping_cubic_remainder Y).2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
  have D:|eps| * |r| * (3*y^2/8)≤|eps| * |r| * (3*(2*eps^2*B)^2/8):=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left C (by norm_num)) (by norm_num))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  exact D.trans_eq (by
    rw [show eps^2=|eps|^2 by rw [sq_abs]]
    ring)

#print axioms exact_area_damping_cubic_remainder
#print axioms actual_area_force_leading_component_remainder
end AdS4CFT3.DiskQES.Angular
