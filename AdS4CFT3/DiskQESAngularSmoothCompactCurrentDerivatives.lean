import AdS4CFT3.DiskQESAngularSmoothCompactExactMomenta

/-!
# Actual C¹ momenta have true continuous divergence and compact support
The exact nonlinear momentum of a smooth compact
nonuniform graph is genuinely C¹. Therefore the
indicated physical radial and angular partial derivatives
are the actual evaluated chart Fréchet derivatives and
are jointly continuous. They vanish outside the enlarged
strict interior support strip. Actual angular graph
periodicity also transfers to its true derivatives and
hence to the nonlinear angular momentum.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def smoothCompactRadialCurrent (ψ : ℝ×ℝ→ℝ) (t φ : ℝ):ℝ:=
  smoothCompactRadialMomentum ψ (t,φ)

def smoothCompactAngularCurrent (ψ : ℝ×ℝ→ℝ) (t φ : ℝ):ℝ:=
  smoothCompactAngularMomentum ψ (t,φ)

theorem actual_chart_radial_partial_of_c1 {f : ℝ×ℝ→ℝ} (C : ContDiff ℝ 1 f) (x : ℝ×ℝ):
    deriv (fun t=>f (t,x.2)) x.1=compactChartPartialR f x :=
  ((C.differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt x.1
    ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))).deriv

theorem actual_chart_angular_partial_of_c1 {f : ℝ×ℝ→ℝ} (C : ContDiff ℝ 1 f) (x : ℝ×ℝ):
    deriv (fun φ=>f (x.1,φ)) x.2=compactChartPartialA f x :=
  ((C.differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))).deriv

theorem actual_chart_partial_continuous_of_c1 {f : ℝ×ℝ→ℝ} (C : ContDiff ℝ 1 f):
    Continuous (compactChartPartialR f) ∧ Continuous (compactChartPartialA f) := by
  have D:Continuous (fderiv ℝ f):=(C.fderiv_right (m:=0) (by decide)).continuous
  exact ⟨D.clm_apply continuous_const,D.clm_apply continuous_const⟩

theorem smooth_compact_current_radial_differentiable {ψ : ℝ×ℝ→ℝ} {a b : ℝ}
    (C : ContDiff ℝ 2 ψ) (A : 0<a) (B : b<1) (K : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0)
    (t φ : ℝ):DifferentiableAt ℝ (fun s=>smoothCompactRadialCurrent ψ s φ) t :=
  (((smooth_compact_momenta_contDiff C A B K).1.differentiable (by norm_num)).comp
    (differentiable_id.prodMk (differentiable_const φ))) t

theorem smooth_compact_current_angular_differentiable {ψ : ℝ×ℝ→ℝ} {a b : ℝ}
    (C : ContDiff ℝ 2 ψ) (A : 0<a) (B : b<1) (K : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0)
    (t φ : ℝ):DifferentiableAt ℝ (smoothCompactAngularCurrent ψ t) φ :=
  (((smooth_compact_momenta_contDiff C A B K).2.differentiable (by norm_num)).comp
    ((differentiable_const t).prodMk differentiable_id)) φ

theorem smooth_compact_radial_current_div_continuous {ψ : ℝ×ℝ→ℝ} {a b : ℝ}
    (C : ContDiff ℝ 2 ψ) (A : 0<a) (B : b<1) (K : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    Continuous (compactCurrentRadialDiv (smoothCompactRadialCurrent ψ)) := by
  have D:ContDiff ℝ 1 (smoothCompactRadialMomentum ψ):=(smooth_compact_momenta_contDiff C A B K).1
  have E:compactCurrentRadialDiv (smoothCompactRadialCurrent ψ)=compactChartPartialR (smoothCompactRadialMomentum ψ):=
    funext fun x=>actual_chart_radial_partial_of_c1 D x
  rw [E]
  exact (actual_chart_partial_continuous_of_c1 D).1

theorem smooth_compact_angular_current_div_continuous {ψ : ℝ×ℝ→ℝ} {a b : ℝ}
    (C : ContDiff ℝ 2 ψ) (A : 0<a) (B : b<1) (K : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    Continuous (compactCurrentAngularDiv (smoothCompactAngularCurrent ψ)) := by
  have D:ContDiff ℝ 1 (smoothCompactAngularMomentum ψ):=(smooth_compact_momenta_contDiff C A B K).2
  have E:compactCurrentAngularDiv (smoothCompactAngularCurrent ψ)=compactChartPartialA (smoothCompactAngularMomentum ψ):=
    funext fun x=>actual_chart_angular_partial_of_c1 D x
  rw [E]
  exact (actual_chart_partial_continuous_of_c1 D).2

theorem smooth_compact_radial_current_div_outside {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (K : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) {x : ℝ×ℝ} (T : x.1∉Icc a b):
    compactCurrentRadialDiv (smoothCompactRadialCurrent ψ) x=0 := by
  have E:(fun t=>smoothCompactRadialCurrent ψ t x.2)=ᶠ[𝓝 x.1] fun _=>0:=by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds T] with t X
    exact (smooth_compact_momenta_outside_support C K (x:=(t,x.2)) X).1
  unfold compactCurrentRadialDiv
  rw [E.deriv_eq,deriv_const]

theorem smooth_compact_angular_current_div_outside {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (K : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) {x : ℝ×ℝ} (T : x.1∉Icc a b):
    compactCurrentAngularDiv (smoothCompactAngularCurrent ψ) x=0 := by
  have E:smoothCompactAngularCurrent ψ x.1=fun _=>0:=
    funext fun φ=>(smooth_compact_momenta_outside_support C K (x:=(x.1,φ)) T).2
  unfold compactCurrentAngularDiv
  rw [E,deriv_const]

theorem smooth_compact_graph_radial_periodic {ψ : ℝ×ℝ→ℝ}
    (P : CirclePeriodicGraph (compactChartGraph ψ)) (t φ : ℝ):
    graphRadial (compactChartGraph ψ) t (φ+2*π)=graphRadial (compactChartGraph ψ) t φ := by
  unfold graphRadial
  rw [show (fun s=>compactChartGraph ψ s (φ+2*π))=(fun s=>compactChartGraph ψ s φ) from funext fun s=>P s φ]

theorem smooth_compact_graph_angular_periodic {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    (P : CirclePeriodicGraph (compactChartGraph ψ)) (t φ : ℝ):
    graphAngular (compactChartGraph ψ) t (φ+2*π)=graphAngular (compactChartGraph ψ) t φ := by
  have F:Differentiable ℝ (compactChartGraph ψ t):=
    (C.differentiable (by norm_num)).comp ((differentiable_const t).prodMk differentiable_id)
  have L:HasDerivAt (compactChartGraph ψ t) (graphAngular (compactChartGraph ψ) t (φ+2*π)) (φ+2*π):=
    (F _).hasDerivAt
  have A:HasDerivAt (fun s:ℝ=>s+2*π) 1 φ:=(hasDerivAt_id φ).add_const _
  have E:=L.comp_of_eq φ A rfl
  have B:(compactChartGraph ψ t ∘ fun s:ℝ=>s+2*π)=compactChartGraph ψ t:=funext fun s=>P t s
  rw [B,mul_one] at E
  exact E.deriv.symm

theorem smooth_compact_angular_current_periodic {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    (P : CirclePeriodicGraph (compactChartGraph ψ)) (t φ : ℝ):
    smoothCompactAngularCurrent ψ t (φ+2*π)=smoothCompactAngularCurrent ψ t φ := by
  unfold smoothCompactAngularCurrent smoothCompactAngularMomentum
  by_cases T:t∈Ioo (0:ℝ) 1
  · rw [if_pos T,if_pos T,←compact_chart_radial_eq C,←compact_chart_angular_eq C,
      ←compact_chart_radial_eq C,←compact_chart_angular_eq C,smooth_compact_graph_radial_periodic P,
      smooth_compact_graph_angular_periodic C P]
  · rw [if_neg T,if_neg T]

#print axioms smooth_compact_radial_current_div_continuous
#print axioms smooth_compact_angular_current_periodic
end AdS4CFT3.DiskQES.Angular
