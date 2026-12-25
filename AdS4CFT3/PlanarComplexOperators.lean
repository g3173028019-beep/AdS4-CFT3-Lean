import AdS4CFT3.PlanarComplexMoments
import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! # Holomorphic Banach-space Volterra and boundary-flux operators
Every Taylor coefficient is a bounded linear operator on the infinitely many
continuous radial profiles; the power series converges in operator norm. -/
noncomputable section
namespace AdS4CFT3.Planar.ComplexMode
open Real Complex Filter Set MeasureTheory DC
open scoped Topology
lemma inner_add {a:ℝ}(ha:0≤a)(ht:a<3)(n:ℕ)(X Y:Space)(v:ℝ):
    inner a n (X+Y) v=inner a n X v+inner a n Y v:=by
  unfold inner;rw [←intervalIntegral.integral_add (kernel_int ha ht n X v) (kernel_int ha ht n Y v)];congr 1;funext r
  unfold kernel DC.lift;simp only [ContinuousMap.add_apply];ring
lemma inner_smul(a:ℝ)(n:ℕ)(c:ℂ)(Y:Space)(v:ℝ):
    inner a n (c • Y) v=c*inner a n Y v:=by
  unfold inner;rw [←intervalIntegral.integral_const_mul];congr 1;funext r
  unfold kernel DC.lift;change _*(c*_) = c*(_*_);ring
def bdyLin{a:ℝ}(ha:0≤a)(ht:a<3)(n:ℕ):Space→ₗ[ℂ]ℂ where
  toFun Y:=inner a n Y 0
  map_add' X Y:=inner_add ha ht n X Y 0
  map_smul' c Y:=inner_smul a n c Y 0
def radLin{a:ℝ}(ha:0≤a)(ht:a<3)(n:ℕ):Space→ₗ[ℂ]Space where
  toFun:=mapOut ha ht n
  map_add' X Y:=by
    ext u;change outer a n (X+Y) u=_+_;unfold outer
    simp_rw [inner_add ha ht];exact intervalIntegral.integral_add (inner_int ha ht n X ..) (inner_int ha ht n Y ..)
  map_smul' c Y:=by
    ext u;change outer a n (c • Y) u=c*outer a n Y u;unfold outer
    simp_rw [inner_smul];exact intervalIntegral.integral_const_mul ..
abbrev EndRad:=Space→L[ℂ]Space
abbrev EndFlux:=Space→L[ℂ]ℂ
def MX{a:ℝ}(ha:0≤a)(ht:a<3)(n:ℕ):EndRad:=(radLin ha ht n).mkContinuous (2*gain a) (mapOut_bound ha ht n)
def JX{a:ℝ}(ha:0≤a)(ht:a<3)(n:ℕ):EndFlux:=(bdyLin ha ht n).mkContinuous (2*gain a) (fun Y=>inner_bound ha ht n Y 0)
lemma mxBound{a:ℝ}(ha:0≤a)(ht:a<3)(n:ℕ):‖MX ha ht n‖≤2*gain a:=(radLin ha ht n).mkContinuous_norm_le (by have:=gain_nonnegative ha ht;positivity) _
lemma jxBound{a:ℝ}(ha:0≤a)(ht:a<3)(n:ℕ):‖JX ha ht n‖≤2*gain a:=(bdyLin ha ht n).mkContinuous_norm_le (by have:=gain_nonnegative ha ht;positivity) _
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
def series(R:ℝ)(M:ℕ→E)(z:ℂ):E:=∑' n:ℕ,(z/(R:ℂ))^n • M n
lemma series_le{R G:ℝ}(rp:0<R){M:ℕ→E}(B:∀n,‖M n‖≤G){z:ℂ}(w:‖z‖≤R/2)(n:ℕ):
    ‖(z/(R:ℂ))^n • M n‖≤(1/2:ℝ)^n*G:=by
  have q:‖z/(R:ℂ)‖≤1/2:=by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp];apply (div_le_iff₀ rp).2;linarith
  rw [norm_smul,norm_pow];exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) q n) (B n) (norm_nonneg _) (by positivity)
lemma series_sum{R G:ℝ}(rp:0<R){M:ℕ→E}(B:∀n,‖M n‖≤G){z:ℂ}(w:‖z‖≤R/2):
    HasSum (fun n:ℕ=>(z/(R:ℂ))^n • M n) (series R M z):=by
  apply Summable.hasSum;apply Summable.of_norm_bounded (((summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num)).mul_right G))
  exact series_le rp B w
theorem operator_holomorphic {R G:ℝ}(rp:0<R){M:ℕ→E}(B:∀n,‖M n‖≤G):DifferentiableOn ℂ (series R M) (Metric.ball 0 (R/2)):=by
  unfold series;apply Complex.differentiableOn_tsum_of_summable_norm (((summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num)).mul_right G)) _ Metric.isOpen_ball
  · intro n z hz;rw [Metric.mem_ball,dist_zero_right] at hz;exact series_le rp B hz.le n
  · intro n;fun_prop
def bulk{a:ℝ}(ha:0≤a)(ht:a<3):ℂ→EndRad:=series (radius a) (MX ha ht)
def UV{a:ℝ}(ha:0≤a)(ht:a<3):ℂ→EndFlux:=series (radius a) (JX ha ht)
lemma bulkAna {a:ℝ}(ha:0≤a)(ht:a<3):AnalyticAt ℂ (bulk ha ht) 0:=
  (operator_holomorphic (rad_pos ht) (mxBound ha ht)).analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by have:=rad_pos ht;positivity)))
lemma uvAna {a:ℝ}(ha:0≤a)(ht:a<3):AnalyticAt ℂ (UV ha ht) 0:=
  (operator_holomorphic (rad_pos ht) (jxBound ha ht)).analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by have:=rad_pos ht;positivity)))
end AdS4CFT3.Planar.ComplexMode
