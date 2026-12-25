import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularVolterra
import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdUV
/-!
# Genuine extremal finite-momentum regularity away from the frequency threshold

One bounded load suffices for the exact single-integral
ingoing field. Holomorphic parameter-integrals, closed
relative dominated convergence and the annular geometric
Picard error imply true analytic radial values on Re s>0
and continuity on the entire nonzero closed causal half-plane.
This applies to both the physical polar rational load and
the axial polynomial load. No hot principal bound or
independent boundary frequency ansatz is used.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

lemma separated_open_open (δ:ℝ):IsOpen (separatedOpen δ):=
  openRight_open.inter (isOpen_lt continuous_const continuous_norm)
lemma separated_open_closed (δ:ℝ):separatedOpen δ⊆separatedClosed δ:=
  fun s S=>⟨open_closed S.1,show δ≤‖s‖ from (show δ<‖s‖ from S.2).le⟩

def annularWeight (osc:Bool) (s:ℂ):ℝ→ℂ:=if osc then w 3 s else fun _=>1
lemma annular_weight_param (osc:Bool) (x:ℝ):Differentiable ℂ (fun s=>annularWeight osc s x):=by
  cases osc
  · exact differentiable_const _
  · exact weight_param 3 x
lemma annular_weight_cap (osc:Bool) {s:ℂ} (S:s∈closedRight) {x:ℝ} (X:x∈Ioc 0 1):
    ‖annularWeight osc s x‖≤1:=by
  cases osc
  · simp [annularWeight]
  · exact threshold_weight_cap S X
lemma annular_weight_patch (A:ExtremalLoadData) (osc:Bool) {s:ℂ} (S:s∈closedRight):
    Patch 0 1 1 A.M (annularWeight osc s) A.V id:=by
  cases osc
  · exact onePatch (A.patch S)
  · exact A.patch S

lemma annular_driving_cap (A:ExtremalLoadData) (osc:Bool) {s:ℂ} (S:s∈closedRight)
    {x B:ℝ} (X:x∈Ioc 0 1) {Y:ℝ→ℂ} (H:‖Y x‖≤B):
    ‖driving 0 1 (annularWeight osc s) A.V Y x‖≤A.M*B:=by
  simp only [driving,trim,if_pos X,norm_mul]
  exact (mul_le_mul (annular_weight_cap osc S X) (mul_le_mul (A.bounded x X) H (norm_nonneg _) A.cap)
    (by positivity) (by norm_num)).trans_eq (one_mul _)

lemma annular_inner_hol (A:ExtremalLoadData) (osc:Bool) {δ B x:ℝ} (X:x∈Icc 0 1)
    {Y:ℂ→ℝ→ℂ} (C:∀s∈separatedOpen δ,Continuous (Y s))
    (D:∀y∈Ioc (0:ℝ) 1,DifferentiableOn ℂ (fun s=>Y s y) (separatedOpen δ))
    (H:∀s∈separatedOpen δ,∀y∈Ioc (0:ℝ) 1,‖Y s y‖≤B):
    DifferentiableOn ℂ (fun s=>inner 0 1 (annularWeight osc s) A.V (Y s) x) (separatedOpen δ):=by
  apply Jost.holomorphic_interval X.1 (separated_open_open δ) (M:=A.M*B)
  · intro s S
    exact (annular_weight_patch A osc (open_closed S.1)).driving_meas (C s S).continuousOn
  · intro y Y'
    have U:y∈Ioc (0:ℝ) 1:=⟨Y'.1,Y'.2.trans X.2⟩
    simp only [driving,trim,if_pos U]
    exact (annular_weight_param osc y).differentiableOn.fun_mul ((D y U).const_mul (A.V y))
  · intro s S y Y'
    have U:y∈Ioc (0:ℝ) 1:=⟨Y'.1,Y'.2.trans X.2⟩
    exact annular_driving_cap A osc (open_closed S.1) U (H s S y U)

lemma annular_inner_closed (A:ExtremalLoadData) (osc:Bool) {δ B x:ℝ} (X:x∈Icc 0 1)
    {Y:ℂ→ℝ→ℂ} (C:∀s∈separatedClosed δ,Continuous (Y s))
    (D:∀y∈Ioc (0:ℝ) 1,ContinuousOn (fun s=>Y s y) (separatedClosed δ))
    (H:∀s∈separatedClosed δ,∀y∈Ioc (0:ℝ) 1,‖Y s y‖≤B):
    ContinuousOn (fun s=>inner 0 1 (annularWeight osc s) A.V (Y s) x) (separatedClosed δ):=by
  intro v V
  unfold Jost.inner
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>A.M*B)
  · filter_upwards [self_mem_nhdsWithin] with s S
    exact ((annular_weight_patch A osc S.1).driving_meas (C s S).continuousOn).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s S
    apply ae_of_all
    intro y Y'
    rw [uIoc_of_le X.1] at Y'
    have U:y∈Ioc (0:ℝ) 1:=⟨Y'.1,Y'.2.trans X.2⟩
    exact annular_driving_cap A osc S.1 U (H s S y U)
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro y Y'
    rw [uIoc_of_le X.1] at Y'
    have U:y∈Ioc (0:ℝ) 1:=⟨Y'.1,Y'.2.trans X.2⟩
    simp only [driving,trim,if_pos U]
    exact ((annular_weight_param osc y).continuous.continuousOn.fun_mul (continuousOn_const.fun_mul (D y U))) v V

lemma annular_action_hol (A:ExtremalLoadData) {δ B x:ℝ} (d:0<δ) (X:x∈Icc 0 1)
    {Y:ℂ→ℝ→ℂ} (C:∀s∈separatedOpen δ,Continuous (Y s))
    (D:∀y∈Ioc (0:ℝ) 1,DifferentiableOn ℂ (fun s=>Y s y) (separatedOpen δ))
    (H:∀s∈separatedOpen δ,∀y∈Ioc (0:ℝ) 1,‖Y s y‖≤B):
    DifferentiableOn ℂ (fun s=>singleAction s (w 3 s) A.V (Y s) x) (separatedOpen δ):=by
  have L:=annular_inner_hol A false X C D H
  have M:=annular_inner_hol A true X C D H
  change DifferentiableOn ℂ (fun s=>inner 0 1 (fun _=>1) A.V (Y s) x) (separatedOpen δ) at L
  change DifferentiableOn ℂ (fun s=>inner 0 1 (w 3 s) A.V (Y s) x) (separatedOpen δ) at M
  exact (L.sub (M.div (weight_param 3 x).differentiableOn (fun s _=>w_nonzero 3 s x))).div
    (differentiableOn_id.const_mul 2) (fun s S=>mul_ne_zero (by norm_num) (separated_nonzero d (separated_open_closed δ S)))

lemma annular_action_closed (A:ExtremalLoadData) {δ B x:ℝ} (d:0<δ) (X:x∈Icc 0 1)
    {Y:ℂ→ℝ→ℂ} (C:∀s∈separatedClosed δ,Continuous (Y s))
    (D:∀y∈Ioc (0:ℝ) 1,ContinuousOn (fun s=>Y s y) (separatedClosed δ))
    (H:∀s∈separatedClosed δ,∀y∈Ioc (0:ℝ) 1,‖Y s y‖≤B):
    ContinuousOn (fun s=>singleAction s (w 3 s) A.V (Y s) x) (separatedClosed δ):=by
  have L:=annular_inner_closed A false X C D H
  have M:=annular_inner_closed A true X C D H
  change ContinuousOn (fun s=>inner 0 1 (fun _=>1) A.V (Y s) x) (separatedClosed δ) at L
  change ContinuousOn (fun s=>inner 0 1 (w 3 s) A.V (Y s) x) (separatedClosed δ) at M
  exact (L.sub (M.div (weight_param 3 x).continuous.continuousOn (fun s _=>w_nonzero 3 s x))).div
    (continuousOn_const.mul continuousOn_id) (fun s S=>mul_ne_zero (by norm_num) (separated_nonzero d S))

theorem annular_iter_hol (A:ExtremalLoadData) (H:ℂ) {δ:ℝ} (d:0<δ) (n:ℕ):
    ∀x∈Icc (0:ℝ) 1,DifferentiableOn ℂ (fun s=>annularIterations A H n s x) (separatedOpen δ):=by
  induction n with
  | zero =>intro x X;exact differentiableOn_const _
  | succ n ih =>
    intro x X
    simp only [annularIterations,projIcc_of_mem threshWidth X]
    apply DifferentiableOn.const_add
    exact annular_action_hol A d X
      (fun s S=>annular_iter_continuous A H (separated_to_punctured d (separated_open_closed δ S)) n)
      (fun y Y=>ih y ⟨Y.1.le,Y.2⟩)
      (fun s S y Y=>annular_iter_cap A H d (separated_open_closed δ S) n ⟨Y.1.le,Y.2⟩)

theorem annular_iter_closed (A:ExtremalLoadData) (H:ℂ) {δ:ℝ} (d:0<δ) (n:ℕ):
    ∀x∈Icc (0:ℝ) 1,ContinuousOn (fun s=>annularIterations A H n s x) (separatedClosed δ):=by
  induction n with
  | zero =>intro x X;exact continuousOn_const
  | succ n ih =>
    intro x X
    simp only [annularIterations,projIcc_of_mem threshWidth X]
    apply ContinuousOn.add continuousOn_const
    exact annular_action_closed A d X
      (fun s S=>annular_iter_continuous A H (separated_to_punctured d S) n)
      (fun y Y=>ih y ⟨Y.1.le,Y.2⟩)
      (fun s S y Y=>annular_iter_cap A H d S n ⟨Y.1.le,Y.2⟩)

theorem annular_field_hol (A:ExtremalLoadData) (H:ℂ) {x:ℝ} (X:x∈Icc 0 1):
    DifferentiableOn ℂ (fun s=>annularSelected A H s x) openRight:=by
  intro s S
  have s0:s≠0:=by intro e;subst s;exact (show ¬(0:ℂ)∈openRight by simp [openRight]) S
  let δ:=‖s‖/2
  have d:0<δ:=div_pos (norm_pos_iff.mpr s0) (by norm_num)
  have N:δ<‖s‖:=by unfold δ;linarith [norm_pos_iff.mpr s0]
  have W:s∈separatedOpen δ:=⟨S,N⟩
  have E:=((annular_selected_uniform A H d X).mono (separated_open_closed δ)).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun n=>annular_iter_hol A H d n x X)) (separated_open_open δ)
  exact ((E s W).differentiableAt ((separated_open_open δ).mem_nhds W)).differentiableWithinAt

theorem annular_field_closed (A:ExtremalLoadData) (H:ℂ) {x:ℝ} (X:x∈Icc 0 1):
    ContinuousOn (fun s=>annularSelected A H s x) closedPuncturedRight:=by
  intro s S
  have s0:s≠0:=by simpa using S.2
  let δ:=‖s‖/2
  have d:0<δ:=div_pos (norm_pos_iff.mpr s0) (by norm_num)
  have N:δ<‖s‖:=by unfold δ;linarith [norm_pos_iff.mpr s0]
  have W:s∈separatedClosed δ:=⟨S.1,N.le⟩
  have E:ContinuousOn (fun s=>annularSelected A H s x) (separatedClosed δ):=
    (annular_selected_uniform A H d X).tendstoLocallyUniformlyOn.continuousOn
      (Eventually.of_forall (fun n=>annular_iter_closed A H d n x X)).frequently
  apply (E s W).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_norm).mem_nhds N)] with t T U
  exact ⟨T.1,U.le⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
