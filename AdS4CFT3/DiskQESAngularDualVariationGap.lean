import AdS4CFT3.DiskQESAngularWeakDualInverseGradient

/-!
# True dual perturbation preserves a uniform gap on a bounded scaled test line
If a given physical current has strictly positive
uniform saturation gap δ, and the scaled norm of a
test direction is bounded by M, then sufficiently
small signed amplitude preserves gap at least δ/2.
The estimate is an elementary exact expansion of the
two-component weighted current square using Cauchy;
no assumed arbitrary L² ball in the saturation disk.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_dual_line_gap_bound {t j k r a s δ M : ℝ}
    (D : 0<δ) (J : δ≤1-t^2*(j^2+k^2)) (M0 : 0≤M)
    (W : t^2*(r^2+a^2)≤M^2) (S : |s|≤1) (E : |s| *M≤δ/8):
    δ/2≤1-t^2*((j+s*r)^2+(k+s*a)^2) := by
  have J0:t^2*(j^2+k^2)≤1:=by linarith only [J,D]
  have K:t^2*|j*r+k*a|≤M:=by
    apply (sq_le_sq₀ (mul_nonneg (sq_nonneg t) (abs_nonneg _)) M0).mp
    rw [mul_pow,sq_abs]
    have Z:(j*r+k*a)^2≤(j^2+k^2)*(r^2+a^2):=by nlinarith only [sq_nonneg (j*a-k*r)]
    have H:t^2*(j^2+k^2)*(t^2*(r^2+a^2))≤M^2:=
      (mul_le_mul_of_nonneg_right J0 (by positivity)).trans (by simpa only [one_mul] using W)
    nlinarith only [mul_le_mul_of_nonneg_left Z (show 0≤(t^2)^2 by positivity),H]
  have X:t^2*s*(j*r+k*a)≤|s| *M:=by
    calc
      _≤t^2*|s*(j*r+k*a)|:=by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _=|s| *(t^2*|j*r+k*a|):=by rw [abs_mul];ring
      _≤_:=mul_le_mul_of_nonneg_left K (abs_nonneg _)
  have D1:δ≤1:=by linarith only [J,mul_nonneg (sq_nonneg t) (add_nonneg (sq_nonneg j) (sq_nonneg k))]
  have B:0≤|s| *M:=mul_nonneg (abs_nonneg _) M0
  have B1:|s| *M≤1:=by linarith only [E,D1]
  have B2:(|s| *M)^2≤δ/8:=by
    have F:=mul_le_mul_of_nonneg_left B1 B
    nlinarith only [F,E]
  have Y:t^2*s^2*(r^2+a^2)≤δ/8:=by
    have F:=mul_le_mul_of_nonneg_left W (sq_nonneg s)
    rw [mul_pow,sq_abs] at B2
    nlinarith only [F,B2]
  nlinarith only [J,X,Y,E,D]

def boundedScaledDualVariation (w : DiskEnergyHilbert) (M : ℝ):Prop:=
  0≤M ∧ ∀ᵐx ∂diskMeasure,x.1^2*((w 0 x)^2+(w 1 x)^2)≤M^2

theorem actual_dual_variation_window_positive {δ M : ℝ} (D : 0<δ) (M0 : 0≤M):
    0<min 1 (δ/(8*(M+1))):=lt_min zero_lt_one (div_pos D (by positivity))

theorem actual_dual_variation_window_gap {j w : DiskEnergyHilbert} {δ M s : ℝ}
    (D : 0<δ) (J : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x)
    (W : boundedScaledDualVariation w M) (S : |s|≤min 1 (δ/(8*(M+1)))):
    ∀ᵐx ∂diskMeasure,δ/2≤actualWeakDualGap (j+s • w) x := by
  have S0:|s|≤1:=S.trans (min_le_left _ _)
  have E:|s| *M≤δ/8:=by
    have S1:|s|≤δ/(8*(M+1)):=S.trans (min_le_right _ _)
    have F:|s| *(8*(M+1))≤δ:=(le_div_iff₀ (mul_pos (by norm_num) (by linarith only [W.1]))).mp S1
    nlinarith only [F,abs_nonneg s]
  filter_upwards [J,W.2,Lp.coeFn_add (j 0) (s • w 0),Lp.coeFn_add (j 1) (s • w 1),
    Lp.coeFn_smul s (w 0),Lp.coeFn_smul s (w 1)] with x A B R T U V
  unfold actualWeakDualGap
  change δ/2≤1-x.1^2*(((j 0+s • w 0:DiskGradientL2) x)^2+((j 1+s • w 1:DiskGradientL2) x)^2)
  rw [R,T,Pi.add_apply,Pi.add_apply,U,V,Pi.smul_apply,Pi.smul_apply]
  exact actual_dual_line_gap_bound D A W.1 B S0 E

#print axioms actual_dual_variation_window_gap
end AdS4CFT3.DiskQES.Angular
