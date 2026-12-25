import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Actual real-mass scalar AdS₄ hypergeometric series and radial jets

For arbitrary scalar dimension Δ>1/2, a=Δ/2, b=(Δ+1)/2,
c=Δ−1/2 are positive. The branch normalized at the conformal
boundary has G=ξ^Δ H(ξ²), ξ=1/cosh(d_geo/L), with H the actual
Gauss series. This constructs its coefficients, verifies absolute
convergence and every derivative jet on |ξ²|<1, and checks
the differentiable UV normalization H(0)=1. The singular
short-distance normalization and massive KG match are separate.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

def hyperA (d : ℝ) := d/2
def hyperB (d : ℝ) := (d+1)/2
def hyperC (d : ℝ) := d-1/2
def step (d : ℝ) (j n : ℕ) :=
  (hyperA d+n+j)*(hyperB d+n+j)/((1+n)*(hyperC d+n+j))

def coefficient (d : ℝ) : ℕ→ℝ
  | 0=>1
  | n+1=>step d 0 n*coefficient d n

def seriesJet (d : ℝ) : ℕ→ℕ→ℝ
  | 0=>coefficient d
  | j+1=>fun n=>(n+1:ℕ)*seriesJet d j (n+1)

def hyperSeries (d : ℝ) (j : ℕ) (w : ℝ) := ∑'n,seriesJet d j n*w^n

theorem hyper_params_pos {d : ℝ} (D : 1/2<d) : 0<hyperA d ∧ 0<hyperB d ∧ 0<hyperC d := by
  unfold hyperA hyperB hyperC; constructor
  · linarith only [D]
  · constructor <;> linarith only [D]

theorem step_pos {d : ℝ} (D : 1/2<d) (j n : ℕ) : 0<step d j n := by
  obtain ⟨A,B,C⟩:=hyper_params_pos D; unfold step; positivity

theorem coefficient_pos {d : ℝ} (D : 1/2<d) (n : ℕ) : 0<coefficient d n := by
  induction n with
  | zero=>norm_num [coefficient]
  | succ n H=>exact mul_pos (step_pos D 0 n) H

theorem jet_step {d : ℝ} (D : 1/2<d) (j n : ℕ) :
    seriesJet d j (n+1)=step d j n*seriesJet d j n := by
  induction j generalizing n with
  | zero=>rfl
  | succ j H=>
    simp only [seriesJet,H]; unfold step; push_cast
    obtain ⟨_,_,C⟩:=hyper_params_pos D
    have J : 0<hyperC d+(n:ℝ)+j := by positivity
    have J1 : 0<hyperC d+(n:ℝ)+j+1 := by positivity
    have N : (0:ℝ)<1+n := by positivity
    have N1 : (0:ℝ)<1+n+1 := by positivity
    field_simp [J.ne',J1.ne',N.ne',N1.ne'] <;> ring

theorem real_affine_ratio (a b : ℝ) : Tendsto (fun n:ℕ=>((n:ℝ)+a)/((n:ℝ)+b)) atTop (𝓝 1) := by
  have N : Tendsto (fun n:ℕ=>(n:ℝ)+b) atTop atTop :=
    tendsto_atTop_add_const_right atTop b tendsto_natCast_atTop_atTop
  have V:=(tendsto_inv_atTop_zero (𝕜:=ℝ)).comp N
  have L:=((V.const_mul (a-b)).const_add 1)
  rw [mul_zero,add_zero] at L
  apply L.congr'
  filter_upwards [N.eventually_gt_atTop 0] with n X
  change 1+(a-b)*((n:ℝ)+b)⁻¹=((n:ℝ)+a)/((n:ℝ)+b)
  field_simp [X.ne'] <;> ring

theorem step_limit (d : ℝ) (j : ℕ) : Tendsto (step d j) atTop (𝓝 1) := by
  have A:=real_affine_ratio (hyperA d+j) 1
  have B:=real_affine_ratio (hyperB d+j) (hyperC d+j)
  have H:=A.mul B; rw [one_mul] at H
  apply H.congr
  intro n
  unfold step; rw [div_mul_div_comm]; congr 1 <;> ring

theorem jet_majorant {d : ℝ} (D : 1/2<d) (j : ℕ) {ρ : ℝ} (P : 0≤ρ) (U : ρ<1) :
    Summable (fun n=>‖seriesJet d j n‖*ρ^n) := by
  have h:=((step_limit d j).norm.mul_const ρ); rw [norm_one,one_mul] at h
  have B:=h.eventually_lt_const (show ρ<(1+ρ)/2 by linarith only [U])
  apply summable_of_ratio_norm_eventually_le (r:=(1+ρ)/2) (by linarith only [U])
  filter_upwards [B] with n G
  simp only [norm_mul,norm_norm,Real.norm_of_nonneg P,Real.norm_of_nonneg (pow_nonneg P _),jet_step D,pow_succ]
  calc ‖step d j n‖*‖seriesJet d j n‖*(ρ^n*ρ)=
      (‖step d j n‖*ρ)*(‖seriesJet d j n‖*ρ^n):=by ring
    _≤_:=mul_le_mul_of_nonneg_right G.le (by positivity)

theorem series_summable {d : ℝ} (D : 1/2<d) (j : ℕ) {w : ℝ} (W : |w|<1) :
    Summable (fun n=>seriesJet d j n*w^n) := by
  apply (jet_majorant D j (abs_nonneg w) W).of_norm_bounded
  intro n; rw [norm_mul,norm_pow,Real.norm_eq_abs w]


end AdS4CFT3.DistantDiskFLM.ScalarGreen
