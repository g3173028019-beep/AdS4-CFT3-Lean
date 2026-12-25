import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusMajorant
import Mathlib.Analysis.SpecificLimits.Normed
/-!
# Uniform convergence bounds for the actual horizon field and two radial derivatives
Choose radius r=1/(8R), where R is the explicit uniform
Frobenius coefficient growth bound. On |x|≤r, terms of
the horizon field and its first two differentiated series
are uniformly dominated by a geometric sequence (1/2)^n,
simultaneously for every |s|≤κ/4. Thus neither field nor
derivative convergence is merely formal.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

def frobRadius (a K c:ℝ):ℝ:=1/(8*frobGrowth a K c)

lemma frobRadius_pos {a:ℝ} (hot:a<3) (K c:ℝ):0<frobRadius a K c:=by
  unfold frobRadius
  have R:=frobGrowth_pos hot K c
  positivity

lemma frobRadius_mul_growth {a:ℝ} (hot:a<3) (K c:ℝ):
    4*frobGrowth a K c*frobRadius a K c=1/2:=by
  unfold frobRadius
  field_simp [(frobGrowth_pos hot K c).ne'] <;>norm_num

lemma frob_nat_succ_le_pow_two (n:ℕ):(n:ℝ)+1≤2^n:=by
  induction n with
  |zero=>norm_num
  |succ n ih=>
    rw [Nat.cast_succ,pow_succ]
    have n0:0≤(n:ℝ):=Nat.cast_nonneg _
    linarith

lemma frob_weight_one_bound (n:ℕ):‖((n+1:ℕ):ℂ)‖≤2*(4:ℝ)^n:=by
  rw [Complex.norm_natCast,Nat.cast_succ]
  have H:=frob_nat_succ_le_pow_two n
  have J:(2:ℝ)^n≤4^n:=pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have K:0≤(4:ℝ)^n:=by positivity
  linarith

lemma frob_weight_two_bound (n:ℕ):‖((n+1:ℕ):ℂ)*((n+2:ℕ):ℂ)‖≤2*(4:ℝ)^n:=by
  rw [norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  push_cast
  have A:=frob_nat_succ_le_pow_two n
  have T:(n:ℝ)+2≤2*((n:ℝ)+1):=by linarith [show 0≤(n:ℝ) from Nat.cast_nonneg _]
  have M:((n:ℝ)+1)*((n:ℝ)+2)≤2*((n:ℝ)+1)^2:=by
    have H:=mul_le_mul_of_nonneg_left T (by positivity:0≤(n:ℝ)+1)
    nlinarith
  have B:((n:ℝ)+1)^2≤((2:ℝ)^n)^2:=pow_le_pow_left₀ (by positivity) A _
  have C:((2:ℝ)^n)^2=(4:ℝ)^n:=by
    rw [←pow_mul,show (4:ℝ)=2^2 by norm_num,←pow_mul,Nat.mul_comm]
  rw [C] at B
  linarith

def frobTerm (a K c:ℝ) (s H x:ℂ) (n:ℕ):ℂ:=frobCoeff a K c s H n*x^n
def frobFirstTerm (a K c:ℝ) (s H x:ℂ) (n:ℕ):ℂ:=
  ((n+1:ℕ):ℂ)*frobCoeff a K c s H (n+1)*x^n
def frobSecondTerm (a K c:ℝ) (s H x:ℂ) (n:ℕ):ℂ:=
  (((n+1:ℕ):ℂ)*((n+2:ℕ):ℂ))*frobCoeff a K c s H (n+2)*x^n

def frobSeriesMajorant (a K c:ℝ) (H:ℂ) (j n:ℕ):ℝ:=
  2*‖H‖*frobGrowth a K c^j*(1/2:ℝ)^n

theorem frob_weighted_term_bound {a K c:ℝ} (hot:a<3) {s x H w:ℂ}
    (S:s∈frobDisk a) (X:‖x‖≤frobRadius a K c) (j n:ℕ)
    (W:‖w‖≤2*(4:ℝ)^n):
    ‖w*frobCoeff a K c s H (n+j)*x^n‖≤frobSeriesMajorant a K c H j n:=by
  let R:=frobGrowth a K c
  have R0:0<R:=frobGrowth_pos hot K c
  have A:‖frobCoeff a K c s H (n+j)‖≤‖H‖*R^(n+j):=
    frob_coeff_geometric_majorant hot S H (n+j)
  have B:4*R*‖x‖≤1/2:=by
    calc
      _≤4*R*frobRadius a K c:=mul_le_mul_of_nonneg_left X (by positivity)
      _=1/2:=frobRadius_mul_growth hot K c
  rw [norm_mul,norm_mul,norm_pow]
  calc
    _≤(2*(4:ℝ)^n)*(‖H‖*R^(n+j))*‖x‖^n:=
      mul_le_mul_of_nonneg_right (mul_le_mul W A (norm_nonneg _) (by positivity)) (by positivity)
    _=2*‖H‖*R^j*(4*R*‖x‖)^n:=by rw [pow_add,mul_pow,mul_pow];ring
    _≤frobSeriesMajorant a K c H j n:=by
      unfold frobSeriesMajorant
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) B _) (by positivity)

theorem frob_term_bound {a K c:ℝ} (hot:a<3) {s x H:ℂ}
    (S:s∈frobDisk a) (X:‖x‖≤frobRadius a K c) (n:ℕ):
    ‖frobTerm a K c s H x n‖≤frobSeriesMajorant a K c H 0 n:=by
  have W:‖(1:ℂ)‖≤2*(4:ℝ)^n:=by
    rw [norm_one]
    have E:1≤(4:ℝ)^n:=one_le_pow₀ (by norm_num)
    linarith
  simpa only [frobTerm,Nat.add_zero,one_mul] using frob_weighted_term_bound hot S X 0 n W

theorem frob_first_term_bound {a K c:ℝ} (hot:a<3) {s x H:ℂ}
    (S:s∈frobDisk a) (X:‖x‖≤frobRadius a K c) (n:ℕ):
    ‖frobFirstTerm a K c s H x n‖≤frobSeriesMajorant a K c H 1 n:=
  frob_weighted_term_bound hot S X 1 n (frob_weight_one_bound n)

theorem frob_second_term_bound {a K c:ℝ} (hot:a<3) {s x H:ℂ}
    (S:s∈frobDisk a) (X:‖x‖≤frobRadius a K c) (n:ℕ):
    ‖frobSecondTerm a K c s H x n‖≤frobSeriesMajorant a K c H 2 n:=
  frob_weighted_term_bound hot S X 2 n (frob_weight_two_bound n)

theorem frob_majorant_summable (a K c:ℝ) (H:ℂ) (j:ℕ):
    Summable (frobSeriesMajorant a K c H j):=by
  unfold frobSeriesMajorant
  exact (summable_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖<1 by norm_num)).mul_left _

def frobField (a K c:ℝ) (s H x:ℂ):ℂ:=∑'n:ℕ,frobTerm a K c s H x n
def frobFirst (a K c:ℝ) (s H x:ℂ):ℂ:=∑'n:ℕ,frobFirstTerm a K c s H x n
def frobSecond (a K c:ℝ) (s H x:ℂ):ℂ:=∑'n:ℕ,frobSecondTerm a K c s H x n

theorem frob_actual_series_summable {a K c:ℝ} (hot:a<3) {s x H:ℂ}
    (S:s∈frobDisk a) (X:‖x‖≤frobRadius a K c):
    Summable (frobTerm a K c s H x)∧Summable (frobFirstTerm a K c s H x)∧
      Summable (frobSecondTerm a K c s H x):=
  ⟨Summable.of_norm_bounded (frob_majorant_summable a K c H 0) (frob_term_bound hot S X),
    Summable.of_norm_bounded (frob_majorant_summable a K c H 1) (frob_first_term_bound hot S X),
    Summable.of_norm_bounded (frob_majorant_summable a K c H 2) (frob_second_term_bound hot S X)⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
