import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusCoefficients
/-!
# Uniform real polynomial coefficient majorants
All recurrence numerators grow at most quadratically in n.
For n≥1 and j=1,2,3 we have |n−j|≤3n. This bounds
the physical three-term recurrence numerators by n²
times explicit finite real constants, independent of s.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

def frobQ₁ (a K c:ℝ):ℝ:=|hotV₀ a K c|+3* |hotF₂ a|
def frobQ₂ (a c:ℝ):ℝ:=|hotV₁ a c|+3* |hotF₃ a|
def frobQ₃ (a:ℝ):ℝ:=|hotV₂ a|+3* |hotF₄ a|

lemma frobQ₁_nonneg (a K c:ℝ):0≤frobQ₁ a K c:=by unfold frobQ₁;positivity
lemma frobQ₂_nonneg (a c:ℝ):0≤frobQ₂ a c:=by unfold frobQ₂;positivity
lemma frobQ₃_nonneg (a:ℝ):0≤frobQ₃ a:=by unfold frobQ₃;positivity

lemma frob_linear_numerator_bound (u v:ℝ) {n:ℕ} (N:0<n) {j:ℝ} (j0:0≤j) (j3:j≤3):
    ‖(u:ℂ)-(n:ℂ)*((n:ℂ)-(j:ℂ))*(v:ℂ)‖≤(|u|+3* |v|)*(n:ℝ)^2:=by
  have nr:0<(n:ℝ):=by exact_mod_cast N
  have n1:1≤(n:ℝ):=by exact_mod_cast Nat.succ_le_of_lt N
  have A:|(n:ℝ)-j|≤3*(n:ℝ):=abs_le.mpr (by constructor <;>linarith)
  have B:1≤(n:ℝ)^2:=by nlinarith
  have C:(n:ℝ) * |(n:ℝ)-j| * |v| ≤ (n:ℝ)*(3*(n:ℝ))* |v|:=by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left A nr.le) (abs_nonneg v)
  have U:|u|≤|u| *(n:ℝ)^2:=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left B (abs_nonneg u)
  calc
    _≤‖(u:ℂ)‖+‖(n:ℂ)*((n:ℂ)-(j:ℂ))*(v:ℂ)‖:=norm_sub_le _ _
    _=|u|+(n:ℝ) * |(n:ℝ)-j| * |v|:=by
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,
        ←ofReal_natCast,←ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        Complex.norm_real,Real.norm_eq_abs]
    _≤|u| *(n:ℝ)^2+(n:ℝ)*(3*(n:ℝ))* |v|:=add_le_add U C
    _=(|u|+3* |v|)*(n:ℝ)^2:=by ring

lemma frobA_norm_bound (a K c:ℝ) {n:ℕ} (N:0<n):
    ‖frobA a K c n‖≤frobQ₁ a K c*(n:ℝ)^2:=by
  unfold frobA frobQ₁
  exact frob_linear_numerator_bound (hotV₀ a K c) (hotF₂ a) N (j:=1) (by norm_num) (by norm_num)

lemma frobB_norm_bound (a c:ℝ) {n:ℕ} (N:0<n):
    ‖frobB a c n‖≤frobQ₂ a c*(n:ℝ)^2:=by
  unfold frobB frobQ₂
  exact frob_linear_numerator_bound (hotV₁ a c) (hotF₃ a) N (j:=2) (by norm_num) (by norm_num)

lemma frobC_norm_bound (a:ℝ) {n:ℕ} (N:0<n):
    ‖frobC a n‖≤frobQ₃ a*(n:ℝ)^2:=by
  unfold frobC frobQ₃
  exact frob_linear_numerator_bound (hotV₂ a) (hotF₄ a) N (j:=3) (by norm_num) (by norm_num)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
