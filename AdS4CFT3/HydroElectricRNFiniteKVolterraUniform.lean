import AdS4CFT3.HydroElectricRNFiniteKGlobalEF
/-!
# Uniform approximation of the actual finite-k solution on the whole causal domain

The all-k compact Volterra problem has one frequency-independent
principal lower bound, one load cap, and hence one damping weight
for all Re s≥0, not merely for small frequency disks. Applied to the
physical (unconjugated) iterates, the geometric error controls both
boundary source and boundary derivative of the globally normalized
ingoing solution. This will justify analytic response and real-axis
limits without assuming Euclidean continuation of a Kubo formula.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology NNReal
namespace AdS4CFT3.Planar.Hydro.FiniteKStability
open AdS4CFT3.Scalar.Thermal

def closedRight:Set ℂ:={s|0≤s.re}
def openRight:Set ℂ:={s|0<s.re}
def iterations (a K c:ℝ) (H:ℂ) : ℕ→ℂ→ℝ→ℂ
  | 0=>fun _ _=>0
  | n+1=>fun s x=>H+Jost.integral 0 1 (w a s) (load a K c) (p a) (iterations a K c H n s) x
def selected (a K c:ℝ) (ha:0≤a) (hot:a<3) (H:ℂ) (s:ℂ):ℝ→ℂ:=
  if h:0≤s.re then slabSolution (K:=K) (c:=c) ha hot h H else 0
def rateCap (a K c:ℝ):ℝ:=Jost.damping (vCap a K c) (gmin a)
def amplitudeCap (a K c:ℝ) (H:ℂ):ℝ:=2*‖H‖*Jost.weight (rateCap a K c) 0 1

lemma selected_eq {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (H:ℂ) (S:s∈closedRight):
    selected a K c ha hot H s=slabSolution (K:=K) (c:=c) ha hot S H:=by
  change 0≤s.re at S
  unfold selected;rw [dif_pos S]

lemma iterate_cont {a K c:ℝ} (ha:0≤a) (hot:a<3) (H:ℂ) {s:ℂ} (S:s∈closedRight) (n:ℕ):
    Continuous (iterations a K c H n s):=by
  induction n with
  | zero=> exact continuous_const
  | succ n ih=>exact continuous_const.add ((global_patch ha hot S).primitive_continuous ih)

lemma rate_pos {a K c:ℝ} (ha:0≤a) (hot:a<3):0<rateCap a K c:=
  (global_patch (K:=K) (c:=c) ha hot (s:=0) (by simp)).damping_pos
lemma rate_small {a K c:ℝ} (ha:0≤a) (hot:a<3):
    vCap a K c/(gmin a*rateCap a K c)≤1/2:=by
  have g0:0<gmin a:=sub_pos.mpr hot |> fun h=>div_pos h (by norm_num)
  apply (div_le_iff₀ (mul_pos g0 (rate_pos ha hot))).mpr
  unfold rateCap Jost.damping;field_simp [g0.ne'];linarith
lemma weight_le {a K c x:ℝ} (ha:0≤a) (hot:a<3) (X:x≤1):
    Jost.weight (rateCap a K c) 0 x≤Jost.weight (rateCap a K c) 0 1:=by
  unfold Jost.weight;apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right X _) (rate_pos ha hot).le

lemma step_zero_local {R b c M:ℝ} {w V:ℝ→ℂ} {p:ℝ→ℝ}
    (A:Jost.Patch R b c M w V p) (H:ℂ) (L:ℝ) (x:Icc R b):
    Jost.step A H L 0 x=H/(Jost.weight L R x:ℂ):=by
  change (H+Jost.integral R b w V p (Jost.amplify A.width.le L 0) x)/(Jost.weight L R x:ℂ)=_
  simp [Jost.integral,Jost.flux,Jost.inner,Jost.driving,Jost.trim,Jost.amplify,Jost.lift]

lemma slab_cap {a K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (S:s∈closedRight)
    (Q:Jost.Solves 0 1 (w a s) (load a K c) (p a) H Y):
    ∀x∈Icc (0:ℝ) 1,‖Y x‖≤2*‖H‖*Jost.weight (rateCap a K c) 0 x:=by
  let A:=global_patch (K:=K) (c:=c) ha hot S
  let L:=rateCap a K c
  let g:=Jost.encode 0 1 L Y Q.continuous
  have E:Jost.step A H L g=g:=Jost.encode_fixed A Q L
  have K:=((Jost.contracting A H).2.dist_le_mul g 0)
  change dist (Jost.step A H L g) (Jost.step A H L 0)≤_ at K
  rw [E,dist_eq_norm,dist_zero_right] at K
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at K
  have bnd:‖Jost.step A H L 0‖≤‖H‖:=by
    apply (ContinuousMap.norm_le _ (norm_nonneg H)).mpr
    intro x;rw [step_zero_local,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Jost.weight_pos ..)]
    exact div_le_self (norm_nonneg _) (Real.one_le_exp (mul_nonneg (rate_pos ha hot).le (sub_nonneg.mpr x.property.1)))
  have B:=norm_le_norm_sub_add g (Jost.step A H L 0)
  have z:‖g‖≤2*‖H‖:=by linarith
  intro x X
  have q:‖Y x/(Jost.weight L 0 x:ℂ)‖≤2*‖H‖:=(g.norm_coe_le_norm ⟨x,X⟩).trans z
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Jost.weight_pos ..)] at q
  exact (div_le_iff₀ (Jost.weight_pos ..)).mp q

theorem picard_error {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (S:s∈closedRight) (H:ℂ) (n:ℕ):
    ∀ x∈Icc (0:ℝ) 1,‖iterations a K c H n s x-selected a K c ha hot H s x‖≤
      ((1/2:ℝ)^n*(2*‖H‖))*Jost.weight (rateCap a K c) 0 x:=by
  rw [selected_eq ha hot H S]
  let A:=global_patch (K:=K) (c:=c) ha hot S
  let Y:=slabSolution (K:=K) (c:=c) ha hot S H
  have Q:Jost.Solves 0 1 (w a s) (load a K c) (p a) H Y:=slab_solution ha hot S H
  let L:=rateCap a K c
  induction n with
  | zero=>intro x X;simpa only [iterations,zero_sub,norm_neg,pow_zero,one_mul] using slab_cap ha hot S Q x X
  | succ n ih=>
    intro x X
    let y:=iterations a K c H n s
    let b:=(1/2:ℝ)^n*(2*‖H‖)
    have b0:0≤b:=by dsimp [b];positivity
    have T:=A.conjugated_bound (rate_pos (K:=K) (c:=c) ha hot) b0 (fun r U=>ih r ⟨U.1.le,U.2⟩) X
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Jost.weight_pos ..)] at T
    have B:=(div_le_iff₀ (Jost.weight_pos ..)).mp (T.trans (mul_le_mul_of_nonneg_right (rate_small (K:=K) (c:=c) ha hot) b0))
    change ‖H+Jost.integral 0 1 (w a s) (load a K c) (p a) y x-Y x‖≤_
    rw [Q.equation x X,add_sub_add_left_eq_sub,←A.integral_sub (iterate_cont ha hot H S n) Q.continuous]
    apply B.trans_eq
    dsimp only [b];rw [pow_succ];ring

lemma picard_cap {a K c:ℝ} (ha:0≤a) (hot:a<3) (H:ℂ) (s:ℂ) (S:s∈closedRight) (n:ℕ) {x:ℝ}
    (X:x∈Icc (0:ℝ) 1):‖iterations a K c H n s x‖≤2*amplitudeCap a K c H:=by
  have p:=picard_error (K:=K) (c:=c) ha hot S H n x X
  have q:=slab_cap ha hot S (slab_solution (K:=K) (c:=c) ha hot S H) x X
  rw [selected_eq ha hot H S] at p
  have B:=norm_le_norm_sub_add (iterations a K c H n s x) (slabSolution (K:=K) (c:=c) ha hot S H x)
  have z:(1/2:ℝ)^n≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  have q0:0≤2*‖H‖:=by positivity
  have r:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z q0) (Jost.weight_pos (rateCap a K c) 0 x).le
  have w:=mul_le_mul_of_nonneg_left (weight_le (K:=K) (c:=c) ha hot X.2) q0
  unfold amplitudeCap
  nlinarith only [p,q,B,r,w]

theorem selected_uniform {a K c:ℝ} (ha:0≤a) (hot:a<3) (H:ℂ) {x:ℝ} (X:x∈Icc (0:ℝ) 1):
    TendstoUniformlyOn (fun n s=>iterations a K c H n s x) (fun s=>selected a K c ha hot H s x) atTop closedRight:=by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε ep
  have t:=((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num)).mul_const
    (2*‖H‖)).mul_const (Jost.weight (rateCap a K c) 0 x)
  simp only [zero_mul] at t
  filter_upwards [t.eventually (Iio_mem_nhds ep)] with n bound
  intro s S
  rw [dist_comm,dist_eq_norm]
  exact (picard_error ha hot S H n x X).trans_lt bound

end AdS4CFT3.Planar.Hydro.FiniteKStability
