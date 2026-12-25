import AdS4CFT3.DiskQESAngularSmoothCompactCurrentDerivatives

/-!
# Actual L² current and divergence data of a smooth compact nonuniform graph
The radial and angular exact momentum components divided
by the appropriate square root Jacobi weight are bounded
pointwise by the actual weighted graph derivatives:
the exact Gram root is ≥1. Thus they are genuinely L²
on the physical disk. The actual continuous divergence
components are compact-interior in depth and bounded
on the actual angular circle, hence physical L² as well.
This supplies the measured current/state-source assumptions
of the full compact Green identity rather than postulating
them for an arbitrary formal current.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem actual_compact_chart_continuous_support_memLp {f : ℝ×ℝ→ℝ}
    (C : Continuous f) {a b : ℝ} (K : ∀x:ℝ×ℝ,x.1∉Icc a b→f x=0):
    MemLp f 2 diskMeasure := by
  obtain ⟨M,L⟩:=(isCompact_Icc.prod (isCompact_Icc (a:=(0:ℝ)) (b:=2*π))).exists_bound_of_continuousOn C.continuousOn
  apply (memLp_const (max 0 M)).mono' C.measurable.aestronglyMeasurable
  filter_upwards [ae_actual_angular_chart] with x X
  by_cases T:x.1∈Icc a b
  · exact (L x ⟨T,Ioc_subset_Icc_self X⟩).trans (le_max_right _ _)
  · rw [K x T,norm_zero]
    exact le_max_left _ _

theorem smooth_compact_radial_div_memLp {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A : 0<a) (B : b<1) (K : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    MemLp (compactCurrentRadialDiv (smoothCompactRadialCurrent ψ)) 2 diskMeasure :=
  actual_compact_chart_continuous_support_memLp (smooth_compact_radial_current_div_continuous C A B K)
    (fun x X=>smooth_compact_radial_current_div_outside C K X)

theorem smooth_compact_angular_div_memLp {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A : 0<a) (B : b<1) (K : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    MemLp (compactCurrentAngularDiv (smoothCompactAngularCurrent ψ)) 2 diskMeasure :=
  actual_compact_chart_continuous_support_memLp (smooth_compact_angular_current_div_continuous C A B K)
    (fun x X=>smooth_compact_angular_current_div_outside C K X)

theorem smooth_compact_weighted_radial_current_memLp {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    (P : CirclePeriodicGraph (compactChartGraph ψ)) {a b : ℝ} (A : 0<a) (B : b<1)
    (K : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    MemLp (fun x:ℝ×ℝ=>smoothCompactRadialCurrent ψ x.1 x.2/sqrt (radialWeight x.1)) 2 diskMeasure := by
  let G:=compact_chart_trial_physical C P A B K
  have M:Measurable (fun x:ℝ×ℝ=>radialWeight x.1):=by unfold radialWeight ang;fun_prop
  have J:Continuous (smoothCompactRadialMomentum ψ):=(smooth_compact_momenta_contDiff C A B K).1.continuous
  apply ((physical_weighted_R_memLp G).norm).mono'
    ((J.measurable.div (continuous_sqrt.measurable.comp M)).aestronglyMeasurable)
  filter_upwards [ae_actual_depth] with x X
  have R:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  let r:=compactChartPartialR ψ x
  let a0:=compactChartPartialA ψ x
  have Q:1≤gramRoot x.1 r a0:=by
    unfold gramRoot
    calc
      (1:ℝ)=sqrt 1:=sqrt_one.symm
      _≤_:=sqrt_le_sqrt (le_add_of_nonneg_right (K_nonneg X r a0))
  have E:(radialWeight x.1*r/gramRoot x.1 r a0)/sqrt (radialWeight x.1)=
      sqrt (radialWeight x.1)*r/gramRoot x.1 r a0:=by
    have Z:=sq_sqrt R.le
    field_simp [(sqrt_pos.mpr R).ne',(zero_lt_one.trans_le Q).ne']
    nlinarith only [congrArg (fun z=>z*r) Z]
  change ‖smoothCompactRadialMomentum ψ x/sqrt (radialWeight x.1)‖≤‖physicalWeightedR (compactChartGraph ψ) x‖
  unfold smoothCompactRadialMomentum physicalWeightedR measuredGraphR
  rw [if_pos X,radialMomentum,compact_chart_radial_eq C, E,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,
    abs_of_pos (zero_lt_one.trans_le Q)]
  exact div_le_self (abs_nonneg _) Q

theorem smooth_compact_weighted_angular_current_memLp {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    (P : CirclePeriodicGraph (compactChartGraph ψ)) {a b : ℝ} (A : 0<a) (B : b<1)
    (K : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    MemLp (fun x:ℝ×ℝ=>smoothCompactAngularCurrent ψ x.1 x.2/sqrt (angularWeight x.1)) 2 diskMeasure := by
  let G:=compact_chart_trial_physical C P A B K
  have M:Measurable (fun x:ℝ×ℝ=>angularWeight x.1):=by unfold angularWeight ang;fun_prop
  have J:Continuous (smoothCompactAngularMomentum ψ):=(smooth_compact_momenta_contDiff C A B K).2.continuous
  apply ((physical_weighted_A_memLp G).norm).mono'
    ((J.measurable.div (continuous_sqrt.measurable.comp M)).aestronglyMeasurable)
  filter_upwards [ae_actual_depth] with x X
  have R:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  let r:=compactChartPartialR ψ x
  let a0:=compactChartPartialA ψ x
  have Q:1≤gramRoot x.1 r a0:=by
    unfold gramRoot
    calc
      (1:ℝ)=sqrt 1:=sqrt_one.symm
      _≤_:=sqrt_le_sqrt (le_add_of_nonneg_right (K_nonneg X r a0))
  have E:(angularWeight x.1*a0/gramRoot x.1 r a0)/sqrt (angularWeight x.1)=
      sqrt (angularWeight x.1)*a0/gramRoot x.1 r a0:=by
    have Z:=sq_sqrt R.le
    field_simp [(sqrt_pos.mpr R).ne',(zero_lt_one.trans_le Q).ne']
    nlinarith only [congrArg (fun z=>z*a0) Z]
  change ‖smoothCompactAngularMomentum ψ x/sqrt (angularWeight x.1)‖≤‖physicalWeightedA (compactChartGraph ψ) x‖
  unfold smoothCompactAngularMomentum physicalWeightedA measuredGraphA
  rw [if_pos X,angularMomentum,compact_chart_angular_eq C,E,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,
    abs_of_pos (zero_lt_one.trans_le Q)]
  exact div_le_self (abs_nonneg _) Q

#print axioms smooth_compact_weighted_radial_current_memLp
#print axioms smooth_compact_weighted_angular_current_memLp
end AdS4CFT3.DiskQES.Angular
