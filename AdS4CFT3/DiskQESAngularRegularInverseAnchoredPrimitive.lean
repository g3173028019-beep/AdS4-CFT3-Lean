import AdS4CFT3.DiskQESAngularRegularInverseCurlClosedChart

/-!
# Actual anchored primitive of a compatible regular periodic physical inverse

If regular unweighted slope representatives R,A have
vanishing classical curl on the closed physical depth
interval and actual angular rim trace A(0,φ)=0,
the literal radial integral h(t,φ)=∫₀ᵗR(s,φ)ds
has both true derivatives R and A. The angular
derivative uses genuine local dominated
differentiation and ordinary radial FTC. This extends
previous compact-support compatibility to slopes
that need not vanish on any endpoint collar.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def anchoredRegularPhysicalPrimitive (R : ℝ×ℝ→ℝ) (t φ : ℝ):ℝ:=
  ∫s in 0..t,R (s,φ)

theorem anchored_regular_primitive_continuous {R : ℝ×ℝ→ℝ} (C : Continuous R):
    Continuous (fun x:ℝ×ℝ=>anchoredRegularPhysicalPrimitive R x.1 x.2) := by
  unfold anchoredRegularPhysicalPrimitive
  have G:Continuous (fun x:(ℝ×ℝ)×ℝ=>R (x.2,x.1.2)):=
    C.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ:=volume) G continuous_fst

theorem anchored_regular_primitive_radial {R : ℝ×ℝ→ℝ} (C : Continuous R) (t φ : ℝ):
    HasDerivAt (fun s=>anchoredRegularPhysicalPrimitive R s φ) (R (t,φ)) t := by
  have A:Continuous (fun x:ℝ=>R (x,φ)):=C.comp (continuous_id.prodMk continuous_const)
  unfold anchoredRegularPhysicalPrimitive
  exact intervalIntegral.integral_hasDerivAt_right (A.intervalIntegrable _ _)
    A.measurable.stronglyMeasurable.stronglyMeasurableAtFilter A.continuousAt

theorem anchored_regular_primitive_angular {R A : ℝ×ℝ→ℝ}
    (CR : ContDiff ℝ 1 R) (CA : ContDiff ℝ 1 A)
    (Curl : ∀t∈Icc (0:ℝ) 1,∀φ:ℝ,classicalPhysicalInverseCurl R A (t,φ)=0)
    (Rim : ∀φ,A (0,φ)=0) {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    HasDerivAt (anchoredRegularPhysicalPrimitive R t) (A (t,φ)) φ := by
  let μ:=volume.restrict (Ioc (0:ℝ) t)
  let f:=fun θ s:ℝ=>R (s,θ)
  let g:=fun θ s:ℝ=>compactChartPartialA R (s,θ)
  have RC:=CR.continuous
  have GC:Continuous (compactChartPartialA R):=(actual_chart_partial_continuous_of_c1 CR).2
  obtain ⟨m,H⟩:=(isCompact_Icc.prod (isCompact_Icc (a:=φ-1) (b:=φ+1))).exists_bound_of_continuousOn
    (s:=Icc (0:ℝ) 1×ˢ Icc (φ-1) (φ+1)) GC.continuousOn
  have FC:∀θ:ℝ,Continuous (f θ):=fun θ=>RC.comp (continuous_id.prodMk continuous_const)
  have VC:Continuous (g φ):=GC.comp (continuous_id.prodMk continuous_const)
  have FI:Integrable (f φ) μ:=(FC φ).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have GD:∀ᵐs ∂μ,∀θ∈Ioo (φ-1) (φ+1),HasDerivAt (fun x=>f x s) (g θ s) θ:=
    ae_of_all _ fun s θ _=>actual_chart_angular_hasDerivAt CR s θ
  have GB:∀ᵐs ∂μ,∀θ∈Ioo (φ-1) (φ+1),‖g θ s‖≤m:=by
    unfold μ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s S
    intro θ Θ
    exact H (s,θ) ⟨⟨S.1.le,S.2.trans T.2⟩,Ioo_subset_Icc_self Θ⟩
  have BI:Integrable (fun _:ℝ=>m) μ:=by unfold μ;exact integrable_const _
  obtain ⟨_,L⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=f) (F':=g) (bound:=fun _=>m)
    (Ioo_mem_nhds (by linarith : φ-1<φ) (by linarith : φ<φ+1))
    (Eventually.of_forall fun θ=>(FC θ).aestronglyMeasurable) FI VC.aestronglyMeasurable GB BI GD
  have E:(fun θ=>∫s,f θ s ∂μ)=anchoredRegularPhysicalPrimitive R t:=by
    funext θ
    unfold μ f anchoredRegularPhysicalPrimitive
    rw [intervalIntegral.integral_of_le T.1]
  rw [E] at L
  apply L.congr_deriv
  have Z:(∫s,g φ s ∂μ)=∫s in 0..t,compactChartPartialR A (s,φ):=by
    unfold μ g
    rw [intervalIntegral.integral_of_le T.1]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s S
    have C0:=Curl s ⟨S.1.le,S.2.trans T.2⟩ φ
    unfold classicalPhysicalInverseCurl at C0
    exact (sub_eq_zero.mp C0).symm
  rw [Z]
  have C0:Continuous (fun s:ℝ=>compactChartPartialR A (s,φ)):=
    (actual_chart_partial_continuous_of_c1 CA).1.comp (continuous_id.prodMk continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>actual_chart_radial_hasDerivAt CA s φ)
    (C0.intervalIntegrable _ _),Rim,sub_zero]

theorem anchored_regular_primitive_periodic {R : ℝ×ℝ→ℝ} (P : CirclePeriodicGraph (compactChartGraph R)):
    CirclePeriodicGraph (anchoredRegularPhysicalPrimitive R) := by
  intro t φ
  unfold anchoredRegularPhysicalPrimitive
  have E:(fun s=>R (s,φ+2*π))=(fun s=>R (s,φ)):=funext fun s=>P s φ
  rw [E]

#print axioms anchored_regular_primitive_angular
end AdS4CFT3.DiskQES.Angular
