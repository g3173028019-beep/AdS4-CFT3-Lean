import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdUniform
/-!
# Generic extremal nonzero-frequency Volterra control on separated causal domains

For either genuine extremal axial or polar load, a positive
frequency separation δ yields one frequency-independent
contracting weight over the entire closed-causal domain
‖s‖≥δ. This is the missing nonextremal-free control for
actual finite-momentum parameter analyticity away from the
threshold. The original nonzero-s single-integral kernel is
used without any modification of the physical radial ODE.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology NNReal
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

structure ExtremalLoadData where
  V:ℝ→ℂ
  M:ℝ
  cap:0≤M
  continuous:ContinuousOn V (Ioc 0 1)
  bounded:∀x∈Ioc (0:ℝ) 1,‖V x‖≤M

def ExtremalLoadData.patch (A:ExtremalLoadData) {s:ℂ} (S:s∈closedRight):
    Patch 0 1 1 A.M (w 3 s) A.V id:=by
  refine ⟨by norm_num,by norm_num,A.cap,?_,A.continuous,continuous_id.continuousOn,?_,ext_weight_order S,A.bounded,?_⟩
  · intro x X;exact (ext_weightD X s).continuousAt.continuousWithinAt
  · intro x X;exact w_nonzero 3 s x
  · intro x X;simp

def closedPuncturedRight:Set ℂ:=closedRight∩{0}ᶜ
def separatedClosed (δ:ℝ):Set ℂ:=closedRight∩{s|δ≤‖s‖}
def separatedOpen (δ:ℝ):Set ℂ:=openRight∩{s|δ<‖s‖}

def annularRate (A:ExtremalLoadData) (δ:ℝ):ℝ:=1+2*A.M/δ

lemma annular_rate_positive (A:ExtremalLoadData) {δ:ℝ} (d:0<δ):0<annularRate A δ:=by
  unfold annularRate
  positivity [A.cap]
lemma annular_rate_small (A:ExtremalLoadData) {δ:ℝ} (d:0<δ) {s:ℂ} (S:s∈separatedClosed δ):
    A.M/(‖s‖*annularRate A δ)≤1/2:=by
  have p:=annular_rate_positive A d
  have sn:0<‖s‖:=d.trans_le S.2
  apply (div_le_iff₀ (mul_pos sn p)).mpr
  have E:δ*annularRate A δ=δ+2*A.M:=by unfold annularRate;field_simp [d.ne'] <;>ring
  have Q:=mul_le_mul_of_nonneg_right S.2 p.le
  rw [E] at Q
  linarith

lemma separated_nonzero {δ:ℝ} (d:0<δ) {s:ℂ} (S:s∈separatedClosed δ):s≠0:=norm_pos_iff.mp (d.trans_le S.2)

def annularSelected (A:ExtremalLoadData) (H:ℂ) (s:ℂ):ℝ→ℂ:=by
  classical
  exact if S:s∈closedPuncturedRight then
    Classical.choose (single_exists (A.patch S.1) (by simpa using S.2) H) else 0

lemma annular_selected_spec (A:ExtremalLoadData) (H:ℂ) {s:ℂ} (S:s∈closedPuncturedRight):
    SingleSolves s (w 3 s) A.V H (annularSelected A H s):=by
  classical
  unfold annularSelected
  rw [dif_pos S]
  exact Classical.choose_spec (single_exists (A.patch S.1) (by simpa using S.2) H)

lemma separated_to_punctured {δ:ℝ} (d:0<δ) {s:ℂ} (S:s∈separatedClosed δ):s∈closedPuncturedRight:=
  ⟨S.1,by simpa using separated_nonzero d S⟩

def annularIterations (A:ExtremalLoadData) (H:ℂ):ℕ→ℂ→ℝ→ℂ
  | 0 =>fun _ _=>0
  | n+1 =>fun s x=>H+singleAction s (w 3 s) A.V (annularIterations A H n s) (projIcc 0 1 threshWidth x)

lemma annular_iter_step (A:ExtremalLoadData) (H s:ℂ) (n:ℕ) {x:ℝ} (X:x∈Icc 0 1):
    annularIterations A H (n+1) s x=H+singleAction s (w 3 s) A.V (annularIterations A H n s) x:=by
  simp only [annularIterations,projIcc_of_mem threshWidth X]

lemma annular_iter_continuous (A:ExtremalLoadData) (H:ℂ) {s:ℂ} (S:s∈closedPuncturedRight) (n:ℕ):
    Continuous (annularIterations A H n s):=by
  induction n with
  | zero =>exact continuous_const
  | succ n ih =>exact continuous_const.add ((single_continuous (A.patch S.1) (by simpa using S.2) ih).restrict.comp continuous_projIcc)

lemma single_step_zero_ext (A:ExtremalLoadData) {s:ℂ} (S:s∈closedRight) (s0:s≠0)
    (H:ℂ) (r:ℝ) (x:Icc (0:ℝ) 1):
    singleStep (A.patch S) s0 H r 0 x=H/(weight r 0 x:ℂ):=by
  change (H+singleAction s (w 3 s) A.V (amplify threshWidth r 0) x)/(weight r 0 x:ℂ)=_
  have E:amplify threshWidth r (0:Jost.Path 0 1)=0:=by funext u;unfold amplify Jost.lift;simp
  rw [E]
  simp [singleAction,Jost.inner,Jost.driving,Jost.trim]

lemma annular_solution_cap (A:ExtremalLoadData) {s H:ℂ} {δ:ℝ} (d:0<δ) (S:s∈separatedClosed δ)
    {Y:ℝ→ℂ} (T:SingleSolves s (w 3 s) A.V H Y):
    ∀x∈Icc (0:ℝ) 1,‖Y x‖≤2*‖H‖*weight (annularRate A δ) 0 x:=by
  let r:=annularRate A δ
  let P:=A.patch S.1
  have s0:=separated_nonzero d S
  let g:=encode 0 1 r Y T.continuous
  have E:singleStep P s0 H r g=g:=single_encode_fixed P s0 T r
  have K:=singleStep_dist P s0 H (annular_rate_positive A d) g 0
  rw [E,dist_eq_norm,dist_zero_right] at K
  have K':‖g-singleStep P s0 H r 0‖≤(1/2:ℝ)*‖g‖:=
    K.trans (mul_le_mul_of_nonneg_right (annular_rate_small A d S) (norm_nonneg _))
  have bnd:‖singleStep P s0 H r 0‖≤‖H‖:=by
    apply (ContinuousMap.norm_le _ (norm_nonneg H)).mpr
    intro x
    rw [single_step_zero_ext A S.1 s0,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)]
    exact div_le_self (norm_nonneg _) (Real.one_le_exp (mul_nonneg (annular_rate_positive A d).le (sub_nonneg.mpr x.property.1)))
  have R:=norm_le_norm_sub_add g (singleStep P s0 H r 0)
  have z:‖g‖≤2*‖H‖:=by linarith
  intro x X
  have q:‖Y x/(weight r 0 x:ℂ)‖≤2*‖H‖:=(g.norm_coe_le_norm ⟨x,X⟩).trans z
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)] at q
  exact (div_le_iff₀ (weight_pos ..)).mp q

theorem annular_picard_error (A:ExtremalLoadData) (H:ℂ) {s:ℂ} {δ:ℝ} (d:0<δ) (S:s∈separatedClosed δ) (n:ℕ):
    ∀x∈Icc (0:ℝ) 1,‖annularIterations A H n s x-annularSelected A H s x‖≤
      ((1/2:ℝ)^n*(2*‖H‖))*weight (annularRate A δ) 0 x:=by
  have S':=separated_to_punctured d S
  have Q:=annular_selected_spec A H S'
  let P:=A.patch S.1
  let r:=annularRate A δ
  induction n with
  | zero =>intro x X;simpa only [annularIterations,zero_sub,norm_neg,pow_zero,one_mul] using annular_solution_cap A d S Q x X
  | succ n ih =>
    intro x X
    let B:ℝ:=(1/2:ℝ)^n*(2*‖H‖)
    have B0:0≤B:=by unfold B;positivity
    have W:=single_weighted_small P (separated_nonzero d S) (h:=annularIterations A H n s-annularSelected A H s) B0 (annular_rate_positive A d) X
      (fun y Y=>ih y ⟨Y.1.le,Y.2⟩)
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)] at W
    have E:= (div_le_iff₀ (Jost.weight_pos r 0 x)).mp (W.trans (mul_le_mul_of_nonneg_right (annular_rate_small A d S) B0))
    rw [annular_iter_step A H s n X,Q.equation x X,add_sub_add_left_eq_sub,
      ←single_sub P s (annular_iter_continuous A H S' n) Q.continuous]
    apply E.trans_eq
    unfold B
    rw [pow_succ]
    ring

def annularAmplitudeCap (A:ExtremalLoadData) (δ:ℝ) (H:ℂ):ℝ:=2*‖H‖*weight (annularRate A δ) 0 1

lemma annular_weight_le (A:ExtremalLoadData) {δ x:ℝ} (d:0<δ) (X:x≤1):
    weight (annularRate A δ) 0 x≤weight (annularRate A δ) 0 1:=by
  unfold weight
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right X _) (annular_rate_positive A d).le)

lemma annular_selected_cap (A:ExtremalLoadData) (H:ℂ) {δ:ℝ} (d:0<δ) {s:ℂ} (S:s∈separatedClosed δ) {x:ℝ} (X:x∈Icc 0 1):
    ‖annularSelected A H s x‖≤annularAmplitudeCap A δ H:=by
  exact (annular_solution_cap A d S (annular_selected_spec A H (separated_to_punctured d S)) x X).trans
    (mul_le_mul_of_nonneg_left (annular_weight_le A d X.2) (by positivity))

lemma annular_iter_cap (A:ExtremalLoadData) (H:ℂ) {δ:ℝ} (d:0<δ) {s:ℂ} (S:s∈separatedClosed δ)
    (n:ℕ) {x:ℝ} (X:x∈Icc 0 1):‖annularIterations A H n s x‖≤2*annularAmplitudeCap A δ H:=by
  have P:=annular_picard_error A H d S n x X
  have Q:=annular_solution_cap A d S (annular_selected_spec A H (separated_to_punctured d S)) x X
  have B:=norm_le_norm_sub_add (annularIterations A H n s x) (annularSelected A H s x)
  have Z:(1/2:ℝ)^n≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  have H0:0≤2*‖H‖:=by positivity
  have R:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Z H0) (weight_pos (annularRate A δ) 0 x).le
  have W:=mul_le_mul_of_nonneg_left (annular_weight_le A d X.2) H0
  unfold annularAmplitudeCap
  nlinarith only [P,Q,B,R,W]

theorem annular_selected_uniform (A:ExtremalLoadData) (H:ℂ) {δ:ℝ} (d:0<δ) {x:ℝ} (X:x∈Icc 0 1):
    TendstoUniformlyOn (fun n s=>annularIterations A H n s x) (fun s=>annularSelected A H s x) atTop (separatedClosed δ):=by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε ep
  have T:=((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num)).mul_const
    (2*‖H‖)).mul_const (weight (annularRate A δ) 0 x)
  simp only [zero_mul] at T
  filter_upwards [T.eventually (Iio_mem_nhds ep)] with n bound
  intro s S
  rw [dist_comm,dist_eq_norm]
  exact (annular_picard_error A H d S n x X).trans_lt bound

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
