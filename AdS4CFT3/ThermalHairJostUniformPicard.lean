import AdS4CFT3.ThermalHairJostSpectralWindow

/-!
# Locally uniform Picard convergence in frequency, up to the horizon

The geometric error estimate holds for the *physical* unconjugated
fields at every point of a compact exterior slab and for every
frequency in the same window. Thus a locally holomorphic Picard
sequence can be passed to the normalized global Jost field.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter
open scoped Topology Interval NNReal

variable {R b c M : ℝ} {w V : ℝ→ℂ} {p S U τ : ℝ→ℝ} {a : ℂ} {h : ℝ→ℂ} {Ω : Set ℂ}

lemma step_zero (A : Patch R b c M w V p) (a : ℂ) (L : ℝ) (x : Icc R b) :
    step A a L 0 x=a/(weight L R x:ℂ) := by
  change (a+integral R b w V p (amplify A.width.le L 0) x)/(weight L R x:ℂ)=_
  simp [integral,flux,inner,driving,trim,amplify,lift]

lemma solution_cap (A : Patch R b c M w V p) (H : Solves R b w V p a h) :
    ∀ x∈Icc R b,‖h x‖≤2*‖a‖*weight (damping M c) R x := by
  let L:=damping M c
  let g:=encode R b L h H.continuous
  have E:=encode_fixed A H L
  have T:step A a L g=g:=E
  have K:=((contracting A a).2.dist_le_mul g 0)
  rw [T,dist_eq_norm,dist_zero_right] at K
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at K
  have bnd:‖step A a L 0‖≤‖a‖:=by
    apply (ContinuousMap.norm_le _ (norm_nonneg a)).mpr
    intro x; rw [step_zero,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)]
    exact div_le_self (norm_nonneg _) (weight_ge_one A.damping_pos.le x.property.1)
  have B:=norm_le_norm_sub_add g (step A a L 0)
  have z:‖g‖≤2*‖a‖:=by linarith
  intro x e
  have x0:‖h x/(weight L R x:ℂ)‖≤2*‖a‖:=(g.norm_coe_le_norm ⟨x,e⟩).trans z
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)] at x0
  exact (div_le_iff₀ (weight_pos ..)).mp x0

theorem Window.picard_error (W : Window R b S U τ Ω) {z : ℂ} (hz : z∈Ω)
    (H : Solves R b (phase z τ) (load z U) (principal S) a h) (n : ℕ) :
    ∀ x∈Icc R b,‖physicalIterate R b S U τ a n z x-h x‖≤
      ((1/2:ℝ)^n*(2*‖a‖))*weight (damping W.M W.c) R x := by
  let L:=damping W.M W.c
  let A:=W.patches z hz
  induction n with
  | zero=>
    intro x e; simpa only [physicalIterate,zero_sub,norm_neg,pow_zero,one_mul] using solution_cap A H x e
  | succ n ih=>
    intro x ex
    let y:=physicalIterate R b S U τ a n z
    let k:=(1/2:ℝ)^n*(2*‖a‖)
    have k0:0≤k:=by dsimp [k]; positivity
    have conv:=A.conjugated_bound A.damping_pos k0 (fun r j=>ih r ⟨j.1.le,j.2⟩) ex
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)] at conv
    have B:=(div_le_iff₀ (weight_pos ..)).mp (conv.trans (mul_le_mul_of_nonneg_right A.damping_small k0))
    change ‖(a+integral R b (phase z τ) (load z U) (principal S) y x)-h x‖≤_
    rw [H.equation x ex,add_sub_add_left_eq_sub,←A.integral_sub (W.iterate_cont a z hz n) H.continuous]
    apply B.trans_eq
    dsimp only [k]; rw [pow_succ]; ring

theorem Window.uniform_at_radius (W : Window R b S U τ Ω) {f : ℂ→ℝ→ℂ}
    (Q : ∀ z∈Ω,Solves R b (phase z τ) (load z U) (principal S) a (f z)) {x : ℝ} (ex : x∈Icc R b) :
    TendstoUniformlyOn (fun n z=>physicalIterate R b S U τ a n z x) (fun z=>f z x) atTop Ω := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε ep
  have t:=((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num)).mul_const
    (2*‖a‖)).mul_const (weight (damping W.M W.c) R x)
  simp only [zero_mul] at t
  filter_upwards [t.eventually (Iio_mem_nhds ep)] with n bound
  intro z hz
  rw [dist_comm,dist_eq_norm]; exact (W.picard_error hz (Q z hz) n x ex).trans_lt bound

#print axioms Window.uniform_at_radius
end AdS4CFT3.Scalar.Thermal.Jost
