import AdS4CFT3.HydroElectricRNFiniteKPolarSpectrum
import AdS4CFT3.HydroElectricRNFiniteKVolterraUniform
/-!
# One frequency-independent Picard control for the true polar wave

The rational physical polar load is frequency independent,
so take a single cap from the zero-Laplace patch. Every other
causal-frequency patch uses this same cap. The actual selected
mode converges uniformly in s from the physical Picard iterates,
not merely from finite-order perturbation theory.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology NNReal
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open AdS4CFT3.Scalar.Thermal

structure Family where
  a : ℝ
  K : ℝ
  c : ℝ
  ha : 0≤a
  hot : a<3
  K0 : 0<K
  rt : rootEq a K c

def Family.cap (F:Family):ℝ :=AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.cap F.ha F.hot F.K0 F.rt (s:=0) (by simp)
def Family.rate (F:Family):ℝ:=Jost.damping F.cap (gmin F.a)
def Family.amplitudeCap (F:Family) (H:ℂ):ℝ:=2*‖H‖*Jost.weight F.rate 0 1

lemma Family.patch (F:Family) {s:ℂ} (C:s∈closedRight):
    Jost.Patch 0 1 (gmin F.a) F.cap (w F.a s) (loadP F.a F.K F.c) (p F.a):=by
  let A:=AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.patch F.ha F.hot F.K0 F.rt C
  let B:=AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.patch F.ha F.hot F.K0 F.rt (s:=0) (by simp)
  exact ⟨A.width,A.lower,B.cap,A.phase,A.load,A.principal,A.nonzero,A.order,B.bounded,A.linear⟩

def Family.iterates (F:Family) (H:ℂ):ℕ→ℂ→ℝ→ℂ
  | 0=>fun _ _=>0
  | n+1=>fun s x=>H+Jost.integral 0 1 (w F.a s) (loadP F.a F.K F.c) (p F.a) (F.iterates H n s) x
def Family.selected (F:Family) (H:ℂ) (s:ℂ):ℝ→ℂ:=
  if C:0≤s.re then lightField F.ha F.hot F.K0 F.rt C H else 0

lemma Family.selected_eq (F:Family) (H:ℂ) {s:ℂ} (C:s∈closedRight):
    F.selected H s=lightField F.ha F.hot F.K0 F.rt C H:=by
  change 0≤s.re at C;unfold Family.selected;rw [dif_pos C]
lemma Family.selected_spec (F:Family) (H:ℂ) {s:ℂ} (C:s∈closedRight):
    Jost.Solves 0 1 (w F.a s) (loadP F.a F.K F.c) (p F.a) H (F.selected H s):=by
  rw [F.selected_eq H C];exact light_spec F.ha F.hot F.K0 F.rt C H

lemma Family.iterates_cont (F:Family) (H:ℂ) {s:ℂ} (C:s∈closedRight) (n:ℕ):
    Continuous (F.iterates H n s):=by
  induction n with
  | zero=>exact continuous_const
  | succ n ih=>exact continuous_const.add ((F.patch C).primitive_continuous ih)
lemma Family.rate_pos (F:Family):0<F.rate:=(F.patch (s:=0) (by simp [closedRight])).damping_pos
lemma Family.rate_small (F:Family):F.cap/(gmin F.a*F.rate)≤1/2:=by
  let G:=F.patch (s:=0) (by simp [closedRight])
  apply (div_le_iff₀ (mul_pos G.lower F.rate_pos)).mpr
  unfold Family.rate Jost.damping
  field_simp [G.lower.ne'];linarith [G.lower]
lemma Family.weight_le (F:Family) {x:ℝ} (X:x≤1):
    Jost.weight F.rate 0 x≤Jost.weight F.rate 0 1:=by
  unfold Jost.weight;apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right X _) F.rate_pos.le

lemma Family.selected_bound (F:Family) (H:ℂ) {s:ℂ} (C:s∈closedRight) {x:ℝ} (X:x∈Icc 0 1):
    ‖F.selected H s x‖≤2*‖H‖*Jost.weight F.rate 0 x:=by
  let A:=F.patch C
  let Y:=F.selected H s
  have Q:=F.selected_spec H C
  let g:=Jost.encode 0 1 F.rate Y Q.continuous
  have E:Jost.step A H F.rate g=g:=Jost.encode_fixed A Q F.rate
  have K:=((Jost.contracting A H).2.dist_le_mul g 0)
  change dist (Jost.step A H F.rate g) (Jost.step A H F.rate 0)≤_ at K
  rw [E,dist_eq_norm,dist_zero_right] at K
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at K
  have bnd:‖Jost.step A H F.rate 0‖≤‖H‖:=by
    apply (ContinuousMap.norm_le _ (norm_nonneg H)).mpr
    intro x;rw [step_zero_local,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Jost.weight_pos ..)]
    exact div_le_self (norm_nonneg _) (Real.one_le_exp (mul_nonneg F.rate_pos.le (sub_nonneg.mpr x.property.1)))
  have B:=norm_le_norm_sub_add g (Jost.step A H F.rate 0)
  have z:‖g‖≤2*‖H‖:=by linarith
  have q:‖Y x/(Jost.weight F.rate 0 x:ℂ)‖≤2*‖H‖:=(g.norm_coe_le_norm ⟨x,X⟩).trans z
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Jost.weight_pos ..)] at q
  exact (div_le_iff₀ (Jost.weight_pos ..)).mp q

theorem Family.picard_error (F:Family) (H:ℂ) {s:ℂ} (C:s∈closedRight) (n:ℕ):
    ∀x∈Icc (0:ℝ) 1,‖F.iterates H n s x-F.selected H s x‖≤
      ((1/2:ℝ)^n*(2*‖H‖))*Jost.weight F.rate 0 x:=by
  let A:=F.patch C
  let Y:=F.selected H s
  have Q:=F.selected_spec H C
  induction n with
  | zero=>intro x X;simpa only [Family.iterates,zero_sub,norm_neg,pow_zero,one_mul] using F.selected_bound H C X
  | succ n ih=>
    intro x X
    let y:=F.iterates H n s
    let b:=(1/2:ℝ)^n*(2*‖H‖)
    have b0:0≤b:=by dsimp [b];positivity
    have T:=A.conjugated_bound F.rate_pos b0 (fun r U=>ih r ⟨U.1.le,U.2⟩) X
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Jost.weight_pos ..)] at T
    have B:=(div_le_iff₀ (Jost.weight_pos ..)).mp (T.trans (mul_le_mul_of_nonneg_right F.rate_small b0))
    change ‖H+Jost.integral 0 1 (w F.a s) (loadP F.a F.K F.c) (p F.a) y x-F.selected H s x‖≤_
    rw [Q.equation x X,add_sub_add_left_eq_sub,←A.integral_sub (F.iterates_cont H C n) Q.continuous]
    apply B.trans_eq
    dsimp only [b];rw [pow_succ];ring

lemma Family.iterate_cap (F:Family) (H:ℂ) {s:ℂ} (C:s∈closedRight) (n:ℕ) {x:ℝ}
    (X:x∈Icc 0 1):‖F.iterates H n s x‖≤2*F.amplitudeCap H:=by
  have p:=F.picard_error H C n x X
  have q:=F.selected_bound H C X
  have B:=norm_le_norm_sub_add (F.iterates H n s x) (F.selected H s x)
  have z:(1/2:ℝ)^n≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  have q0:0≤2*‖H‖:=by positivity
  have r:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z q0) (Jost.weight_pos F.rate 0 x).le
  have w:=mul_le_mul_of_nonneg_left (F.weight_le X.2) q0
  unfold Family.amplitudeCap
  nlinarith only [p,q,B,r,w]

theorem Family.selected_uniform (F:Family) (H:ℂ) {x:ℝ} (X:x∈Icc (0:ℝ) 1):
    TendstoUniformlyOn (fun n s=>F.iterates H n s x) (fun s=>F.selected H s x) atTop closedRight:=by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε ep
  have t:=((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num)).mul_const
    (2*‖H‖)).mul_const (Jost.weight F.rate 0 x)
  simp only [zero_mul] at t
  filter_upwards [t.eventually (Iio_mem_nhds ep)] with n bound
  intro s S
  rw [dist_comm,dist_eq_norm]
  exact (F.picard_error H S n x X).trans_lt bound

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
