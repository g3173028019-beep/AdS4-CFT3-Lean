import AdS4CFT3.HydroElectricRNFiniteKPolarUniform
import AdS4CFT3.HydroElectricRNFiniteKAnalyticMaster
/-!
# Actual causal holomorphy of the all-charge polar incoming mode

The optical factor and the true rational load admit uniform
bounds on the closed causal domain. Holomorphic parameter
integration of the genuine Picard iterates and convergence of
these iterates give holomorphy of the selected incoming field.
Closed-relative continuity includes undamped Fourier-axis data.
-/
noncomputable section
open Set Filter Real Complex MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open AdS4CFT3.Scalar.Thermal

lemma Family.driving_bound (F:Family) {s:ℂ} (C:s∈closedRight) {x B:ℝ}
    (X:x∈Ioc 0 1) {Y:ℂ→ℝ→ℂ} (H:∀t∈Ioc (0:ℝ) 1,‖Y s t‖≤B):
    ‖Jost.driving 0 1 (w F.a s) (loadP F.a F.K F.c) (Y s) x‖≤F.cap*B:=by
  simp only [Jost.driving,Jost.trim,if_pos X,norm_mul]
  have A:=F.patch C
  have b:=mul_le_mul (A.bounded x X) (H x X) (norm_nonneg _) A.cap
  exact (mul_le_mul (optical_cap F.ha F.hot C X) b (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).trans_eq (one_mul _)

lemma Family.inner_hol (F:Family) {B x:ℝ} {Y:ℂ→ℝ→ℂ}
    (X:x∈Ioc (0:ℝ) 1)
    (C:∀s∈openRight,Continuous (Y s))
    (D:∀t∈Ioc (0:ℝ) 1,DifferentiableOn ℂ (fun s=>Y s t) openRight)
    (H:∀s∈openRight,∀t∈Ioc (0:ℝ) 1,‖Y s t‖≤B):
    DifferentiableOn ℂ (fun s=>Jost.inner 0 1 (w F.a s) (loadP F.a F.K F.c) (Y s) x) openRight:=by
  apply Jost.holomorphic_interval X.1.le openRight_open (M:=F.cap*B)
  · exact fun s S=>(F.patch (open_closed S)).driving_meas (C s S).continuousOn
  · intro t T
    have i:t∈Ioc (0:ℝ) 1:=⟨T.1,T.2.trans X.2⟩
    simpa only [Jost.driving,Jost.trim,if_pos i] using
      ((weight_param F.a t).differentiableOn.fun_mul ((D t i).const_mul (loadP F.a F.K F.c t)))
  · intro s S t T;exact F.driving_bound (open_closed S) ⟨T.1,T.2.trans X.2⟩ (H s S)

lemma Family.flux_hol (F:Family) {B x:ℝ} {Y:ℂ→ℝ→ℂ}
    (X:x∈Ioc (0:ℝ) 1)
    (C:∀s∈openRight,Continuous (Y s))
    (D:∀t∈Ioc (0:ℝ) 1,DifferentiableOn ℂ (fun s=>Y s t) openRight)
    (H:∀s∈openRight,∀t∈Ioc (0:ℝ) 1,‖Y s t‖≤B):
    DifferentiableOn ℂ (fun s=>Jost.flux 0 1 (w F.a s) (loadP F.a F.K F.c) (p F.a) (Y s) x) openRight:=by
  simp only [Jost.flux,Jost.trim,if_pos X]
  exact (F.inner_hol X C D H).div ((weight_param F.a x).differentiableOn.mul_const _)
    (fun s _=>mul_ne_zero (w_nonzero F.a s x) (p_nonzero F.ha F.hot X))

theorem Family.iterate_hol (F:Family) (H:ℂ) (n:ℕ):
    ∀x∈Icc (0:ℝ) 1,DifferentiableOn ℂ (fun s=>F.iterates H n s x) openRight:=by
  induction n with
  | zero=>intro x X;change DifferentiableOn ℂ (fun _ :ℂ=>(0:ℂ)) openRight;fun_prop
  | succ n ih=>
    intro x X
    let B:=2*F.amplitudeCap H
    have B0:0≤B:=by unfold B Family.amplitudeCap;exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Jost.weight_pos ..).le)
    let Y:=F.iterates H n
    have C:∀s∈openRight,Continuous (Y s):=fun s S=>F.iterates_cont H (open_closed S) n
    have D:∀t∈Ioc (0:ℝ) 1,DifferentiableOn ℂ (fun s=>Y s t) openRight:=fun t T=>ih t ⟨T.1.le,T.2⟩
    have Vb:∀s∈openRight,∀t∈Ioc (0:ℝ) 1,‖Y s t‖≤B:=
      fun s S t T=>F.iterate_cap H (open_closed S) n ⟨T.1.le,T.2⟩
    apply DifferentiableOn.const_add
    apply Jost.holomorphic_interval X.1 openRight_open (M:=F.cap*B/gmin F.a)
    · exact fun s S=>(F.patch (open_closed S)).flux_meas (C s S).continuousOn B0 (Vb s S)
    · exact fun t T=>F.flux_hol ⟨T.1,T.2.trans X.2⟩ C D Vb
    · exact fun s S t _=>(F.patch (open_closed S)).flux_bound B0 (Vb s S) t

theorem Family.selected_hol (F:Family) (H:ℂ) {x:ℝ} (X:x∈Icc 0 1):
    DifferentiableOn ℂ (fun s=>F.selected H s x) openRight:=
  ((F.selected_uniform H X).mono open_closed).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun n=>F.iterate_hol H n x X)) openRight_open

lemma relative_integral {x M:ℝ} {F:ℂ→ℝ→ℂ} (X:0≤x)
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

lemma Family.inner_closed (F:Family) {B x:ℝ} {Y:ℂ→ℝ→ℂ}
    (X:x∈Ioc (0:ℝ) 1)
    (C:∀s∈closedRight,Continuous (Y s))
    (D:∀t∈Ioc (0:ℝ) 1,ContinuousOn (fun s=>Y s t) closedRight)
    (H:∀s∈closedRight,∀t∈Ioc (0:ℝ) 1,‖Y s t‖≤B):
    ContinuousOn (fun s=>Jost.inner 0 1 (w F.a s) (loadP F.a F.K F.c) (Y s) x) closedRight:=by
  apply relative_integral X.1.le (M:=F.cap*B)
  · exact fun s S=>(F.patch S).driving_meas (C s S).continuousOn
  · intro t T
    have i:t∈Ioc (0:ℝ) 1:=⟨T.1,T.2.trans X.2⟩
    simpa only [Jost.driving,Jost.trim,if_pos i] using
      ((weight_param F.a t).continuous.continuousOn.fun_mul (continuousOn_const.fun_mul (D t i)))
  · intro s S t T;exact F.driving_bound S ⟨T.1,T.2.trans X.2⟩ (H s S)

lemma Family.flux_closed (F:Family) {B x:ℝ} {Y:ℂ→ℝ→ℂ}
    (X:x∈Ioc (0:ℝ) 1)
    (C:∀s∈closedRight,Continuous (Y s))
    (D:∀t∈Ioc (0:ℝ) 1,ContinuousOn (fun s=>Y s t) closedRight)
    (H:∀s∈closedRight,∀t∈Ioc (0:ℝ) 1,‖Y s t‖≤B):
    ContinuousOn (fun s=>Jost.flux 0 1 (w F.a s) (loadP F.a F.K F.c) (p F.a) (Y s) x) closedRight:=by
  simp only [Jost.flux,Jost.trim,if_pos X]
  exact (F.inner_closed X C D H).div ((weight_param F.a x).continuous.continuousOn.mul continuousOn_const)
    (fun s _=>mul_ne_zero (w_nonzero F.a s x) (p_nonzero F.ha F.hot X))

theorem Family.iterate_closed (F:Family) (H:ℂ) (n:ℕ):
    ∀x∈Icc (0:ℝ) 1,ContinuousOn (fun s=>F.iterates H n s x) closedRight:=by
  induction n with
  | zero=>intro x X;exact continuousOn_const
  | succ n ih=>
    intro x X
    let B:=2*F.amplitudeCap H
    have B0:0≤B:=by unfold B Family.amplitudeCap;exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Jost.weight_pos ..).le)
    let Y:=F.iterates H n
    have C:∀s∈closedRight,Continuous (Y s):=fun s S=>F.iterates_cont H S n
    have D:∀t∈Ioc (0:ℝ) 1,ContinuousOn (fun s=>Y s t) closedRight:=fun t T=>ih t ⟨T.1.le,T.2⟩
    have Vb:∀s∈closedRight,∀t∈Ioc (0:ℝ) 1,‖Y s t‖≤B:=
      fun s S t T=>F.iterate_cap H S n ⟨T.1.le,T.2⟩
    apply ContinuousOn.add continuousOn_const
    apply relative_integral X.1 (M:=F.cap*B/gmin F.a)
    · exact fun s S=>(F.patch S).flux_meas (C s S).continuousOn B0 (Vb s S)
    · exact fun t T=>F.flux_closed ⟨T.1,T.2.trans X.2⟩ C D Vb
    · exact fun s S t _=>(F.patch S).flux_bound B0 (Vb s S) t

theorem Family.selected_closed (F:Family) (H:ℂ) {x:ℝ} (X:x∈Icc 0 1):
    ContinuousOn (fun s=>F.selected H s x) closedRight:=
  (F.selected_uniform H X).tendstoLocallyUniformlyOn.continuousOn
    (Eventually.of_forall (fun n=>F.iterate_closed H n x X)).frequently

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
