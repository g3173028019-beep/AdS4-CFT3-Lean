import AdS4CFT3.HydroElectricRNFiniteKIRDimensions
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.SmoothSeries
/-!
# Actual generic (noninteger) AdS₂ hypergeometric radial series

For arbitrary real IR dimension δ and Re μ≥0, the optical ingoing
problem uses parameters (δ,δ+μ;1+μ). We construct the coefficients
and all termwise derivatives recursively, prove their norm-ratio
majorant on every compact subinterval of |x|<1, and hence obtain
actual summable radial jets. No restriction to the discrete
integer-weight Legendre tower is necessary.
-/
noncomputable section
open Set Filter Complex Real
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatHypergeom

def fac (d:ℝ) (μ:ℂ) (j n:ℕ):ℂ:=
  ((d:ℂ)+(n:ℂ)+(j:ℂ))*((d:ℂ)+μ+(n:ℂ)+(j:ℂ))/
    (((1:ℂ)+(n:ℂ))*((1:ℂ)+μ+(n:ℂ)+(j:ℂ)))
def coeff (d:ℝ) (μ:ℂ):ℕ→ℂ
  | 0=>1
  | n+1=>fac d μ 0 n*coeff d μ n
def jet (d:ℝ) (μ:ℂ):ℕ→ℕ→ℂ
  | 0=>coeff d μ
  | j+1=>fun n=>(n+1:ℕ)*jet d μ j (n+1)
def series (d:ℝ) (μ:ℂ) (j:ℕ) (x:ℝ):ℂ:=∑'n,jet d μ j n*(x:ℂ)^n

lemma nat_one_ne (n:ℕ):((1:ℂ)+(n:ℂ))≠0:=by
  intro e;have r:=congrArg Complex.re e
  simp [Complex.add_re] at r
  have p:0≤(n:ℝ):=by positivity
  linarith

lemma μden_ne {μ:ℂ} (M:0≤μ.re) (j n:ℕ):
    (1+μ+(n:ℂ)+(j:ℂ))≠0:=by
  intro e;have r:=congrArg Complex.re e
  simp [Complex.add_re] at r
  have p:0≤(n:ℝ):=by positivity
  have q:0≤(j:ℝ):=by positivity
  linarith

theorem jet_step (d:ℝ) {μ:ℂ} (M:0≤μ.re) (j n:ℕ):
    jet d μ j (n+1)=fac d μ j n*jet d μ j n:=by
  induction j generalizing n with
  | zero=>rfl
  | succ j ih=>
    simp only [jet,ih]
    unfold fac
    push_cast
    have n0:=nat_one_ne n
    have n1:=nat_one_ne (n+1)
    have d0:=μden_ne M (j+1) n
    have d1:=μden_ne M j (n+1)
    push_cast at n1 d0 d1
    have t:((1:ℂ)+μ+(n:ℂ)+(j:ℂ)+1)≠0:=by simpa only [add_assoc,add_comm,add_left_comm] using d1
    field_simp [n0,n1,d0,d1,t] <;>ring

lemma complex_nat_inv (b:ℂ):
    Tendsto (fun n:ℕ=>((n:ℂ)+b)⁻¹) atTop (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have N:Tendsto (fun n:ℕ=>‖(n:ℂ)+b‖) atTop atTop:=by
    have T:Tendsto (fun n:ℕ=>(n:ℝ)-‖b‖) atTop atTop:=by
      simpa only [sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-‖b‖) (show Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop))
    apply tendsto_atTop_mono' _ _ T
    filter_upwards with n
    have e:=norm_sub_le ((n:ℂ)+b) b
    rw [add_sub_cancel_right,Complex.norm_natCast] at e
    linarith
  simpa only [norm_inv,Function.comp_def] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp N

lemma affine_ratio (a b:ℂ):
    Tendsto (fun n:ℕ=>((n:ℂ)+a)/((n:ℂ)+b)) atTop (𝓝 1):=by
  have N:∀ᶠn:ℕ in atTop,(n:ℂ)+b≠0:=by
    have nt:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
    filter_upwards [nt.eventually_gt_atTop (‖b‖+1)] with n N
    intro e
    have A:=congrArg norm e;simp at A
    have c:=norm_sub_le ((n:ℂ)+b) b
    rw [add_sub_cancel_right,Complex.norm_natCast,e,norm_zero] at c;linarith
  have L:=((complex_nat_inv b).const_mul (a-b)).const_add 1
  rw [mul_zero,add_zero] at L
  apply L.congr'
  filter_upwards [N] with n N
  field_simp [N] <;>ring

theorem fac_limit (d:ℝ) (μ:ℂ) (j:ℕ):
    Tendsto (fac d μ j) atTop (𝓝 1):=by
  have A:=affine_ratio ((d:ℂ)+(j:ℂ)) 1
  have B:=affine_ratio ((d:ℂ)+μ+(j:ℂ)) (1+μ+(j:ℂ))
  have H:=A.mul B;rw [one_mul] at H
  apply H.congr'
  filter_upwards with n
  unfold fac;rw [div_mul_div_comm]
  congr 1 <;>ring

theorem jet_majorant (d:ℝ) {μ:ℂ} (M:0≤μ.re) (j:ℕ) {t:ℝ} (tp:0≤t) (t1:t<1):
    Summable (fun n=>‖jet d μ j n‖*t^n):=by
  have h:=((fac_limit d μ j).norm.mul_const t)
  rw [norm_one,one_mul] at h
  have B:=h.eventually_lt_const (show t<(1+t)/2 by linarith)
  apply summable_of_ratio_norm_eventually_le (r:=(1+t)/2) (by linarith)
  filter_upwards [B] with n E
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),jet_step d M,
    norm_mul,pow_succ]
  calc ‖fac d μ j n‖*‖jet d μ j n‖*(t^n*t)=
      (‖fac d μ j n‖*t)*(‖jet d μ j n‖*t^n):=by ring
    _≤_:=mul_le_mul_of_nonneg_right E.le (by positivity)

theorem series_summable (d:ℝ) {μ:ℂ} (M:0≤μ.re) (j:ℕ) {x:ℝ} (X:|x|<1):
    Summable (fun n=>jet d μ j n*(x:ℂ)^n):=by
  apply (jet_majorant d M j (abs_nonneg x) X).of_norm_bounded
  intro n;rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]

lemma term_derivative (d:ℝ) (μ:ℂ) (j n:ℕ) (x:ℝ):
    HasDerivAt (fun y:ℝ=>jet d μ j (n+1)*(y:ℂ)^(n+1)) (jet d μ (j+1) n*(x:ℂ)^n) x:=by
  apply (((hasDerivAt_id' x).ofReal_comp.fun_pow (n+1)).const_mul (jet d μ j (n+1))).congr_deriv
  simp only [jet,Nat.add_sub_cancel]
  push_cast;ring

set_option maxHeartbeats 750000 in
theorem actual_series_derivative (d:ℝ) {μ:ℂ} (M:0≤μ.re) (j:ℕ) {x:ℝ} (X:|x|<1):
    HasDerivAt (series d μ j) (series d μ (j+1) x) x:=by
  let r:ℝ:=(|x|+1)/2
  have r0:0<r:=by dsimp [r];linarith [abs_nonneg x]
  have r1:r<1:=by dsimp [r];linarith
  have xr:|x|<r:=by dsimp [r];linarith
  have xD:x∈Ioo (-r) r:=abs_lt.mp xr
  have zeroD:(0:ℝ)∈Ioo (-r) r:=⟨by linarith,r0⟩
  have major:=jet_majorant d M (j+1) r0.le r1
  have J:HasDerivAt (fun y:ℝ=>∑'n:ℕ,jet d μ j (n+1)*(y:ℂ)^(n+1))
      (series d μ (j+1) x) x:=by
    apply hasDerivAt_tsum_of_isPreconnected major isOpen_Ioo isPreconnected_Ioo
      (fun n y _=>term_derivative d μ j n y) _ zeroD ((series_summable d M j (by norm_num:|(0:ℝ)|<1)).comp_injective Nat.succ_injective) xD
    intro n y Y
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr Y).le _) (norm_nonneg _)
  apply (J.const_add (jet d μ j 0)).congr_of_eventuallyEq
  filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds X] with y Y
  have B:=series_summable d M j Y
  unfold series
  rw [tsum_eq_zero_add' (B.comp_injective Nat.succ_injective)]
  simp

theorem hypergeom_tip (d:ℝ) (μ:ℂ):
    series d μ 0 0=1:=by
  unfold series
  rw [tsum_eq_single 0]
  · simp [coeff,jet]
  · intro n h; simp [zero_pow h]

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatHypergeom
