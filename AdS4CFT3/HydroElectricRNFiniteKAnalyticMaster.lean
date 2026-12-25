import AdS4CFT3.HydroElectricRNFiniteKVolterraUniform
import AdS4CFT3.ThermalHairJostHolomorphicIntegral
/-!
# The true arbitrary-real-k master seed is holomorphic and has closed boundary values

Both radial integrals of each optical Picard iterate are holomorphic
for Re s>0 and relatively continuous on Re s≥0. The RN optical
depth is nonnegative, making the phase cap one on the *whole* causal
frequency domain. Together with the global RN weighted Picard error,
this yields actual, rather than formal, parameter regularity.
-/
noncomputable section
open Set Filter Real Complex MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability
open AdS4CFT3.Scalar.Thermal

lemma openRight_open:IsOpen openRight:=isOpen_lt continuous_const Complex.continuous_re
lemma open_closed:openRight⊆closedRight:=by
  intro s S;change 0≤s.re;change 0<s.re at S;exact S.le
lemma weight_param (a x:ℝ):Differentiable ℂ (fun s=>w a s x):=by
  unfold w phase;fun_prop

lemma optical_cap {a x:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (S:s∈closedRight) (X:x∈Ioc (0:ℝ) 1):
    ‖w a s x‖≤1:=by
  have U:=reverse_chart X
  have b:=logarithmic_depth_bound ha hot U
  have l:Real.log (1-(1-x))≤0:=Real.log_nonpos (sub_pos.mpr U.2).le (sub_le_self _ U.1)
  have d:0≤depth a (1-x):=by linarith
  rw [weight_norm]
  have h:-(2*s.re)*depth a (1-x)≤0:=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [show 0≤s.re from S]) d
  exact (Real.exp_le_exp.mpr h).trans_eq Real.exp_zero

lemma driving_cap {a K c B x:ℝ} {s:ℂ} {Y:ℂ→ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (S:s∈closedRight) (X:x∈Ioc (0:ℝ) 1)
    (H:∀t∈Ioc (0:ℝ) 1,‖Y s t‖≤B):
    ‖Jost.driving 0 1 (w a s) (load a K c) (Y s) x‖≤vCap a K c*B:=by
  simp only [Jost.driving,Jost.trim,if_pos X,norm_mul]
  have A:=global_patch (K:=K) (c:=c) ha hot S
  have H0:=mul_le_mul (A.bounded x X) (H x X) (norm_nonneg _) A.cap
  exact (mul_le_mul (optical_cap ha hot S X) H0 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).trans_eq (one_mul _)

lemma inner_hol {a K c B x:ℝ} {Y:ℂ→ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (X:x∈Ioc (0:ℝ) 1)
    (C:∀s∈openRight,Continuous (Y s))
    (D:∀t∈Ioc (0:ℝ) 1,DifferentiableOn ℂ (fun s=>Y s t) openRight)
    (H:∀s∈openRight,∀t∈Ioc (0:ℝ) 1,‖Y s t‖≤B):
    DifferentiableOn ℂ (fun s=>Jost.inner 0 1 (w a s) (load a K c) (Y s) x) openRight:=by
  apply Jost.holomorphic_interval X.1.le openRight_open (M:=vCap a K c*B)
  · exact fun s S=>(global_patch (K:=K) (c:=c) ha hot (open_closed S)).driving_meas (C s S).continuousOn
  · intro t T
    have i:t∈Ioc (0:ℝ) 1:=⟨T.1,T.2.trans X.2⟩
    simpa only [Jost.driving,Jost.trim,if_pos i] using
      ((weight_param a t).differentiableOn.fun_mul ((D t i).const_mul (load a K c t)))
  · intro s S t T;exact driving_cap ha hot (open_closed S) ⟨T.1,T.2.trans X.2⟩ (H s S)

lemma flux_hol {a K c B x:ℝ} {Y:ℂ→ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (X:x∈Ioc (0:ℝ) 1)
    (C:∀s∈openRight,Continuous (Y s))
    (D:∀t∈Ioc (0:ℝ) 1,DifferentiableOn ℂ (fun s=>Y s t) openRight)
    (H:∀s∈openRight,∀t∈Ioc (0:ℝ) 1,‖Y s t‖≤B):
    DifferentiableOn ℂ (fun s=>Jost.flux 0 1 (w a s) (load a K c) (p a) (Y s) x) openRight:=by
  simp only [Jost.flux,Jost.trim,if_pos X]
  exact (inner_hol ha hot X C D H).div ((weight_param a x).differentiableOn.mul_const _)
    (fun s _=>mul_ne_zero (w_nonzero a s x) (p_nonzero ha hot X))

theorem iterate_hol {a K c:ℝ} (ha:0≤a) (hot:a<3) (H:ℂ) (n:ℕ) :
    ∀x∈Icc (0:ℝ) 1,DifferentiableOn ℂ (fun s=>iterations a K c H n s x) openRight:=by
  induction n with
  | zero=>intro x X;change DifferentiableOn ℂ (fun _ :ℂ=>(0:ℂ)) openRight;fun_prop
  | succ n ih=>
    intro x X
    let B:=2*amplitudeCap a K c H
    have B0:0≤B:=by unfold B amplitudeCap;exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Jost.weight_pos ..).le)
    let Y:=iterations a K c H n
    have C:∀s∈openRight,Continuous (Y s):=fun s S=>iterate_cont ha hot H (open_closed S) n
    have D:∀t∈Ioc (0:ℝ) 1,DifferentiableOn ℂ (fun s=>Y s t) openRight:=fun t T=>ih t ⟨T.1.le,T.2⟩
    have Vb:∀s∈openRight,∀t∈Ioc (0:ℝ) 1,‖Y s t‖≤B:=
      fun s S t T=>picard_cap ha hot H s (open_closed S) n ⟨T.1.le,T.2⟩
    apply DifferentiableOn.const_add
    apply Jost.holomorphic_interval X.1 openRight_open (M:=vCap a K c*B/gmin a)
    · exact fun s S=>(global_patch (K:=K) (c:=c) ha hot (open_closed S)).flux_meas (C s S).continuousOn B0 (Vb s S)
    · exact fun t T=>flux_hol ha hot ⟨T.1,T.2.trans X.2⟩ C D Vb
    · exact fun s S t _=>(global_patch (K:=K) (c:=c) ha hot (open_closed S)).flux_bound B0 (Vb s S) t

theorem selected_hol {a K c:ℝ} (ha:0≤a) (hot:a<3) (H:ℂ) {x:ℝ} (X:x∈Icc 0 1):
    DifferentiableOn ℂ (fun s=>selected a K c ha hot H s x) openRight:=
  ((selected_uniform ha hot H X).mono open_closed).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun n=>iterate_hol ha hot H n x X)) openRight_open

private lemma compact_relative_integral {x M:ℝ} {F:ℂ→ℝ→ℂ} (X:0≤x)
    (m:∀s∈closedRight,Measurable (F s)) (C:∀t∈Ioc (0:ℝ) x,ContinuousOn (fun s=>F s t) closedRight)
    (B:∀s∈closedRight,∀t∈Ioc (0:ℝ) x,‖F s t‖≤M):
    ContinuousOn (fun s=>∫t in (0:ℝ)..x,F s t) closedRight:=by
  intro v V
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>M)
  · filter_upwards [self_mem_nhdsWithin] with s S using (m s S).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s S;apply ae_of_all;intro t T
    rw [uIoc_of_le X] at T;exact B s S t T
  · exact intervalIntegrable_const
  · apply ae_of_all;intro t T;rw [uIoc_of_le X] at T;exact C t T v V

lemma inner_closed {a K c B x:ℝ} {Y:ℂ→ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (X:x∈Ioc (0:ℝ) 1)
    (C:∀s∈closedRight,Continuous (Y s))
    (D:∀t∈Ioc (0:ℝ) 1,ContinuousOn (fun s=>Y s t) closedRight)
    (H:∀s∈closedRight,∀t∈Ioc (0:ℝ) 1,‖Y s t‖≤B):
    ContinuousOn (fun s=>Jost.inner 0 1 (w a s) (load a K c) (Y s) x) closedRight:=by
  apply compact_relative_integral X.1.le (M:=vCap a K c*B)
  · exact fun s S=>(global_patch (K:=K) (c:=c) ha hot S).driving_meas (C s S).continuousOn
  · intro t T
    have i:t∈Ioc (0:ℝ) 1:=⟨T.1,T.2.trans X.2⟩
    simpa only [Jost.driving,Jost.trim,if_pos i] using
      ((weight_param a t).continuous.continuousOn.fun_mul (continuousOn_const.fun_mul (D t i)))
  · intro s S t T;exact driving_cap ha hot S ⟨T.1,T.2.trans X.2⟩ (H s S)

lemma flux_closed {a K c B x:ℝ} {Y:ℂ→ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (X:x∈Ioc (0:ℝ) 1)
    (C:∀s∈closedRight,Continuous (Y s))
    (D:∀t∈Ioc (0:ℝ) 1,ContinuousOn (fun s=>Y s t) closedRight)
    (H:∀s∈closedRight,∀t∈Ioc (0:ℝ) 1,‖Y s t‖≤B):
    ContinuousOn (fun s=>Jost.flux 0 1 (w a s) (load a K c) (p a) (Y s) x) closedRight:=by
  simp only [Jost.flux,Jost.trim,if_pos X]
  exact (inner_closed ha hot X C D H).div ((weight_param a x).continuous.continuousOn.mul continuousOn_const)
    (fun s _=>mul_ne_zero (w_nonzero a s x) (p_nonzero ha hot X))

theorem iterate_closed {a K c:ℝ} (ha:0≤a) (hot:a<3) (H:ℂ) (n:ℕ):
    ∀x∈Icc (0:ℝ) 1,ContinuousOn (fun s=>iterations a K c H n s x) closedRight:=by
  induction n with
  | zero=>intro x X;exact continuousOn_const
  | succ n ih=>
    intro x X
    let B:=2*amplitudeCap a K c H
    have B0:0≤B:=by unfold B amplitudeCap;exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Jost.weight_pos ..).le)
    let Y:=iterations a K c H n
    have C:∀s∈closedRight,Continuous (Y s):=fun s S=>iterate_cont ha hot H S n
    have D:∀t∈Ioc (0:ℝ) 1,ContinuousOn (fun s=>Y s t) closedRight:=fun t T=>ih t ⟨T.1.le,T.2⟩
    have Vb:∀s∈closedRight,∀t∈Ioc (0:ℝ) 1,‖Y s t‖≤B:=
      fun s S t T=>picard_cap ha hot H s S n ⟨T.1.le,T.2⟩
    apply ContinuousOn.add continuousOn_const
    apply compact_relative_integral X.1 (M:=vCap a K c*B/gmin a)
    · exact fun s S=>(global_patch (K:=K) (c:=c) ha hot S).flux_meas (C s S).continuousOn B0 (Vb s S)
    · exact fun t T=>flux_closed ha hot ⟨T.1,T.2.trans X.2⟩ C D Vb
    · exact fun s S t _=>(global_patch (K:=K) (c:=c) ha hot S).flux_bound B0 (Vb s S) t

theorem selected_closed {a K c:ℝ} (ha:0≤a) (hot:a<3) (H:ℂ) {x:ℝ} (X:x∈Icc 0 1):
    ContinuousOn (fun s=>selected a K c ha hot H s x) closedRight:=
  (selected_uniform ha hot H X).tendstoLocallyUniformlyOn.continuousOn
    (Eventually.of_forall (fun n=>iterate_closed ha hot H n x X)).frequently

end AdS4CFT3.Planar.Hydro.FiniteKStability
