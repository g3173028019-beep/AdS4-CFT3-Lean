import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Sharp physical weighted two-component cubic-source stability
Write the genuine Jacobi-weighted gradients as (r,a) and
(s,b). Their physical quadratic densities are half their
Euclidean squared radii. The geometric quartic variation
source is this quadratic times each weighted component.
On the bounded quadratic-density ball, this actual cubic
source is globally Lipschitz in the two-component metric.
The conservative constant 5B follows by separate radial
and angular component estimates and a true Euclidean
square inequality, not by assuming bounded derivatives.
-/
noncomputable section
open Real
namespace AdS4CFT3.DiskQES.Angular

def pairJacobiQuad (r a : ℝ):ℝ := (r^2+a^2)/2

theorem pair_jacobi_quad_nonneg (r a : ℝ):0≤pairJacobiQuad r a:=by unfold pairJacobiQuad;positivity

theorem bounded_component_abs_product {B x y : ℝ} (X : x^2≤2*B) (Y : y^2≤2*B):
    |x| * |y|≤2*B := by
  have S:=sq_nonneg (|x|-|y|)
  rw [sub_sq,sq_abs,sq_abs] at S
  nlinarith only [S,X,Y]

theorem bounded_pair_cubic_radial_difference {B r a s b : ℝ} (B0 : 0≤B)
    (H : pairJacobiQuad r a≤B) (G : pairJacobiQuad s b≤B):
    |pairJacobiQuad r a*r-pairJacobiQuad s b*s|≤3*B* |r-s|+2*B* |a-b| := by
  have R:r^2≤2*B:=by unfold pairJacobiQuad at H;nlinarith only [H,sq_nonneg a]
  have A:a^2≤2*B:=by unfold pairJacobiQuad at H;nlinarith only [H,sq_nonneg r]
  have S:s^2≤2*B:=by unfold pairJacobiQuad at G;nlinarith only [G,sq_nonneg b]
  have T:b^2≤2*B:=by unfold pairJacobiQuad at G;nlinarith only [G,sq_nonneg s]
  have P:|r+s| * |s|≤4*B:=by
    have E:=mul_le_mul_of_nonneg_right (abs_add_le r s) (abs_nonneg s)
    nlinarith only [E,bounded_component_abs_product R S,bounded_component_abs_product S S]
  have Q:|a+b| * |s|≤4*B:=by
    have E:=mul_le_mul_of_nonneg_right (abs_add_le a b) (abs_nonneg s)
    nlinarith only [E,bounded_component_abs_product A S,bounded_component_abs_product T S]
  have X:pairJacobiQuad r a*r-pairJacobiQuad s b*s=
    pairJacobiQuad r a*(r-s)+((r-s)*(r+s)+(a-b)*(a+b))*s/2:=by
    unfold pairJacobiQuad;ring
  rw [X]
  have C:|pairJacobiQuad r a*(r-s)|≤B* |r-s|:=by
    rw [abs_mul,abs_of_nonneg (pair_jacobi_quad_nonneg r a)]
    exact mul_le_mul_of_nonneg_right H (abs_nonneg _)
  have M:|((r-s)*(r+s)+(a-b)*(a+b))*s/2|≤
      (|r-s| * |r+s|+|a-b| * |a+b|)* |s|/2:=by
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_mul]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul])
  have U:=mul_le_mul_of_nonneg_left P (abs_nonneg (r-s))
  have V:=mul_le_mul_of_nonneg_left Q (abs_nonneg (a-b))
  exact (abs_add_le _ _).trans ((add_le_add C M).trans (by nlinarith only [U,V]))

theorem bounded_pair_cubic_angular_difference {B r a s b : ℝ} (B0 : 0≤B)
    (H : pairJacobiQuad r a≤B) (G : pairJacobiQuad s b≤B):
    |pairJacobiQuad r a*a-pairJacobiQuad s b*b|≤3*B* |a-b|+2*B* |r-s| := by
  have E:pairJacobiQuad a r=pairJacobiQuad r a:=by unfold pairJacobiQuad;ring
  have L:pairJacobiQuad b s=pairJacobiQuad s b:=by unfold pairJacobiQuad;ring
  rw [←E] at H
  rw [←L] at G
  have D:=bounded_pair_cubic_radial_difference B0 H G
  rw [E,L] at D
  exact D

theorem bounded_pair_cubic_squared_difference {B r a s b : ℝ} (B0 : 0≤B)
    (H : pairJacobiQuad r a≤B) (G : pairJacobiQuad s b≤B):
    (pairJacobiQuad r a*r-pairJacobiQuad s b*s)^2+
      (pairJacobiQuad r a*a-pairJacobiQuad s b*b)^2≤
      25*B^2*((r-s)^2+(a-b)^2) := by
  have R:=bounded_pair_cubic_radial_difference B0 H G
  have A:=bounded_pair_cubic_angular_difference B0 H G
  have X:= (sq_le_sq₀ (abs_nonneg _) (by positivity :
    0≤3*B* |r-s|+2*B* |a-b|)).mpr R
  have Y:= (sq_le_sq₀ (abs_nonneg _) (by positivity :
    0≤3*B* |a-b|+2*B* |r-s|)).mpr A
  rw [sq_abs] at X Y
  have J:=mul_nonneg (sq_nonneg B) (sq_nonneg (|r-s|-|a-b|))
  rw [sub_sq,sq_abs,sq_abs] at J
  have U:(3*B* |r-s|+2*B* |a-b|)^2+(3*B* |a-b|+2*B* |r-s|)^2=
      13*B^2*((r-s)^2+(a-b)^2)+24*B^2* |r-s| * |a-b|:=by
    calc
      _=13*B^2*(|r-s|^2+|a-b|^2)+24*B^2* |r-s| * |a-b|:=by ring
      _=_:=by rw [sq_abs,sq_abs]
  nlinarith only [X,Y,J,U]

theorem bounded_pair_cubic_scaled_squared_difference {B r a s b t : ℝ} (B0 : 0≤B)
    (H : pairJacobiQuad r a≤B) (G : pairJacobiQuad s b≤B) (T : 0≤t) (T1 : t≤1):
    (t^2*pairJacobiQuad r a*r-t^2*pairJacobiQuad s b*s)^2+
      (t^2*pairJacobiQuad r a*a-t^2*pairJacobiQuad s b*b)^2≤
      25*B^2*((r-s)^2+(a-b)^2) := by
  have C:=bounded_pair_cubic_squared_difference B0 H G
  have X:t^4≤1:=pow_le_one₀ T T1
  have N:0≤(pairJacobiQuad r a*r-pairJacobiQuad s b*s)^2+
      (pairJacobiQuad r a*a-pairJacobiQuad s b*b)^2:=by positivity
  calc
    _=t^4*((pairJacobiQuad r a*r-pairJacobiQuad s b*s)^2+
      (pairJacobiQuad r a*a-pairJacobiQuad s b*b)^2):=by ring
    _≤_:= (mul_le_mul_of_nonneg_right X N).trans_eq (one_mul _)|>.trans C

#print axioms bounded_pair_cubic_scaled_squared_difference
end AdS4CFT3.DiskQES.Angular
