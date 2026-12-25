import AdS4CFT3.HydroElectricRNFiniteKAnalyticMaster
/-!
# Hot RN common-cap parameter continuity including zero frequency

For fixed nonextremal background a<3 the genuine radial
Volterra problem has one positive horizon coefficient gmin.
A bounded set of radial loads (K,c), including K=0 and c=c₀,
therefore shares an integrable outer flux bound and a
uniform Picard contraction cap for every causal s.
This is the requisite joint rather than separate parameter
continuity, and is specific to the regular hot horizon.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotJoint
open AdS4CFT3.Scalar.Thermal

abbrev Parameter := ℝ × (ℝ × ℂ)
def domain (a M:ℝ):Set Parameter:={z | vCap a z.1 z.2.1≤M ∧ z.2.2∈closedRight}
def jointIter (a:ℝ) (H:ℂ) (n:ℕ) (z:Parameter):ℝ→ℂ:=
  iterations a z.1 z.2.1 H n z.2.2
def jointSelected (a:ℝ) (ha:0≤a) (hot:a<3) (H:ℂ) (z:Parameter):ℝ→ℂ:=
  selected a z.1 z.2.1 ha hot H z.2.2
def jointCap (a M:ℝ) (H:ℂ):ℝ:=2*‖H‖*Jost.weight (Jost.damping M (gmin a)) 0 1

lemma domain_cap {a M:ℝ} {z:Parameter} (Z:z∈domain a M):vCap a z.1 z.2.1≤M:=Z.1
lemma domain_causal {a M:ℝ} {z:Parameter} (Z:z∈domain a M):z.2.2∈closedRight:=Z.2
lemma joint_cap_nonnegative (a M:ℝ) (H:ℂ):0≤jointCap a M H:=by
  unfold jointCap
  positivity [Jost.weight_pos (Jost.damping M (gmin a)) 0 1]

lemma common_patch {a M:ℝ} (ha:0≤a) (hot:a<3) {z:Parameter} (Z:z∈domain a M):
    Jost.Patch 0 1 (gmin a) M (w a z.2.2) (load a z.1 z.2.1) (p a):=by
  let A:=global_patch (K:=z.1) (c:=z.2.1) ha hot Z.2
  exact ⟨A.width,A.lower,A.cap.trans Z.1,A.phase,A.load,A.principal,A.nonzero,A.order,
    fun x X=>(A.bounded x X).trans Z.1,A.linear⟩

lemma joint_weight_bound {a M:ℝ} (ha:0≤a) (hot:a<3) {z:Parameter} (Z:z∈domain a M)
    {x:ℝ} (X:x≤1):
    Jost.weight (rateCap a z.1 z.2.1) 0 x≤Jost.weight (Jost.damping M (gmin a)) 0 1:=by
  have g0:0<gmin a:=by unfold gmin;positivity
  refine (weight_le ha hot X).trans ?_
  unfold Jost.weight rateCap Jost.damping
  apply Real.exp_le_exp.mpr
  simp only [sub_zero,mul_one,add_le_add_iff_left]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Z.1 (by norm_num)) g0.le

lemma joint_amplitude_cap {a M:ℝ} (ha:0≤a) (hot:a<3) {z:Parameter} (Z:z∈domain a M) (H:ℂ):
    amplitudeCap a z.1 z.2.1 H≤jointCap a M H:=by
  unfold amplitudeCap jointCap
  exact mul_le_mul_of_nonneg_left (joint_weight_bound ha hot Z le_rfl) (by positivity)

lemma joint_iter_bound {a M:ℝ} (ha:0≤a) (hot:a<3) (H:ℂ) (n:ℕ)
    {z:Parameter} (Z:z∈domain a M) {x:ℝ} (X:x∈Icc 0 1):
    ‖jointIter a H n z x‖≤2*jointCap a M H:=
  (picard_cap ha hot H z.2.2 Z.2 n X).trans
    (mul_le_mul_of_nonneg_left (joint_amplitude_cap ha hot Z H) (by norm_num))

lemma joint_selected_bound {a M:ℝ} (ha:0≤a) (hot:a<3) (H:ℂ)
    {z:Parameter} (Z:z∈domain a M) {x:ℝ} (X:x∈Icc 0 1):
    ‖jointSelected a ha hot H z x‖≤jointCap a M H:=by
  unfold jointSelected
  rw [selected_eq ha hot H Z.2]
  exact (slab_cap ha hot Z.2 (slab_solution ha hot Z.2 H) x X).trans
    (mul_le_mul_of_nonneg_left (joint_weight_bound ha hot Z X.2) (by positivity))

lemma joint_uniform {a M:ℝ} (ha:0≤a) (hot:a<3) (H:ℂ) {x:ℝ} (X:x∈Icc 0 1):
    TendstoUniformlyOn (fun n z=>jointIter a H n z x) (fun z=>jointSelected a ha hot H z x)
      atTop (domain a M):=by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε ep
  have t: Tendsto (fun n:ℕ=>(1/2:ℝ)^n * jointCap a M H) atTop (𝓝 0):=by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num)).mul_const (jointCap a M H)
  filter_upwards [t.eventually (Iio_mem_nhds ep)] with n B
  intro z Z
  rw [dist_comm,dist_eq_norm]
  have E:=picard_error (K:=z.1) (c:=z.2.1) ha hot Z.2 H n x X
  apply E.trans_lt
  apply lt_of_le_of_lt _ B
  unfold jointCap
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (joint_weight_bound ha hot Z X.2) (by positivity)) (by positivity)

lemma joint_integral_continuous {x M:ℝ} {A:Set Parameter} {F:Parameter→ℝ→ℂ} (X:0≤x)
    (m:∀z∈A,Measurable (F z)) (C:∀t∈Ioc (0:ℝ) x,ContinuousOn (fun z=>F z t) A)
    (B:∀z∈A,∀t∈Ioc (0:ℝ) x,‖F z t‖≤M):
    ContinuousOn (fun z=>∫t in (0:ℝ)..x,F z t) A:=by
  intro z Z
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>M)
  · filter_upwards [self_mem_nhdsWithin] with v V using (m v V).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with v V
    apply ae_of_all
    intro t T;rw [uIoc_of_le X] at T;exact B v V t T
  · exact intervalIntegrable_const
  · apply ae_of_all;intro t T;rw [uIoc_of_le X] at T;exact C t T z Z

lemma weight_joint_continuous (a t:ℝ):Continuous (fun z:Parameter=>w a z.2.2 t):=by
  unfold w phase;fun_prop
lemma load_joint_continuous (a t:ℝ):Continuous (fun z:Parameter=>load a z.1 z.2.1 t):=by
  unfold load V;fun_prop

lemma joint_inner_continuous {a M B x:ℝ} (ha:0≤a) (hot:a<3) (X:x∈Ioc 0 1)
    {Y:Parameter→ℝ→ℂ} (C:∀z∈domain a M,Continuous (Y z))
    (T:∀t∈Ioc (0:ℝ) 1,ContinuousOn (fun z=>Y z t) (domain a M))
    (U:∀z∈domain a M,∀t∈Ioc (0:ℝ) 1,‖Y z t‖≤B):
    ContinuousOn (fun z=>Jost.inner 0 1 (w a z.2.2) (load a z.1 z.2.1) (Y z) x) (domain a M):=by
  apply joint_integral_continuous X.1.le (M:=M*B)
  · exact fun z Z=>(common_patch ha hot Z).driving_meas (C z Z).continuousOn
  · intro t T'
    have t0:t∈Ioc (0:ℝ) 1:=⟨T'.1,T'.2.trans X.2⟩
    simp only [Jost.driving,Jost.trim,if_pos t0]
    change ContinuousOn ((fun z:Parameter=>w a z.2.2 t)*((fun z:Parameter=>load a z.1 z.2.1 t)*(fun z:Parameter=>Y z t))) (domain a M)
    exact (weight_joint_continuous a t).continuousOn.mul ((load_joint_continuous a t).continuousOn.mul (T t t0))
  · intro z Z t T'
    have t0:t∈Ioc (0:ℝ) 1:=⟨T'.1,T'.2.trans X.2⟩
    have A:=common_patch ha hot Z
    simp only [Jost.driving,Jost.trim,if_pos t0,norm_mul]
    have V:=mul_le_mul (A.bounded t t0) (U z Z t t0) (norm_nonneg _) A.cap
    exact (mul_le_mul (optical_cap ha hot Z.2 t0) V (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).trans_eq (one_mul _)

lemma joint_flux_continuous {a M B x:ℝ} (ha:0≤a) (hot:a<3) (X:x∈Ioc 0 1)
    {Y:Parameter→ℝ→ℂ} (C:∀z∈domain a M,Continuous (Y z))
    (T:∀t∈Ioc (0:ℝ) 1,ContinuousOn (fun z=>Y z t) (domain a M))
    (U:∀z∈domain a M,∀t∈Ioc (0:ℝ) 1,‖Y z t‖≤B):
    ContinuousOn (fun z=>Jost.flux 0 1 (w a z.2.2) (load a z.1 z.2.1) (p a) (Y z) x) (domain a M):=by
  simp only [Jost.flux,Jost.trim,if_pos X]
  exact (joint_inner_continuous ha hot X C T U).div
    ((weight_joint_continuous a x).continuousOn.mul continuousOn_const)
    (fun z _=>mul_ne_zero (w_nonzero a z.2.2 x) (p_nonzero ha hot X))

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotJoint
