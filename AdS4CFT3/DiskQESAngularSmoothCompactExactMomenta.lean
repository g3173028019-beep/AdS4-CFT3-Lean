import AdS4CFT3.DiskQESAngularCompatibleNonradialPhysicalEntropy
import AdS4CFT3.DiskQESAngularCompactChartTrial

/-!
# Actual exact physical momenta of a smooth compact nonuniform chart graph
For a supplied C² chart graph ψ with literal radial
support strictly inside the physical disk, define both
actual nonlinear physical momenta by the exact Gram
factor on the physical interior and zero elsewhere.
These are genuinely C¹ on the entire chart: the
apparently singular endpoint weights cause no problem
because the graph is identically zero in endpoint
collars. Their actual support and derivatives can thus
be used to compute a genuine nonradial affine divergence
state force, with no purely formal current.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def smoothCompactRadialMomentum (ψ : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  if x.1∈Ioo (0:ℝ) 1 then radialMomentum x.1 (compactChartPartialR ψ x) (compactChartPartialA ψ x) else 0

def smoothCompactAngularMomentum (ψ : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  if x.1∈Ioo (0:ℝ) 1 then angularMomentum x.1 (compactChartPartialR ψ x) (compactChartPartialA ψ x) else 0

theorem smooth_compact_chart_partials_contDiff {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ):
    ContDiff ℝ 1 (compactChartPartialR ψ) ∧ ContDiff ℝ 1 (compactChartPartialA ψ) := by
  have D:ContDiff ℝ 1 (fderiv ℝ ψ):=C.fderiv_right (m:=1) (by decide)
  exact ⟨D.clm_apply contDiff_const,D.clm_apply contDiff_const⟩

theorem smooth_compact_momenta_outside_support {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (K : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) {x : ℝ×ℝ} (T:x.1∉Icc a b):
    smoothCompactRadialMomentum ψ x=0 ∧ smoothCompactAngularMomentum ψ x=0 := by
  have ⟨R,A⟩:=compact_chart_derivatives_outside K (φ:=x.2) T
  rw [compact_chart_radial_eq C] at R
  rw [compact_chart_angular_eq C] at A
  change compactChartPartialR ψ x=0 at R
  change compactChartPartialA ψ x=0 at A
  unfold smoothCompactRadialMomentum smoothCompactAngularMomentum
  rw [R,A]
  by_cases X:x.1∈Ioo (0:ℝ) 1
  · rw [if_pos X,if_pos X]
    unfold radialMomentum angularMomentum
    simp
  · rw [if_neg X,if_neg X]
    exact ⟨rfl,rfl⟩

theorem smooth_compact_momenta_contDiff_at_interior {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {x : ℝ×ℝ} (T : x.1∈Ioo (0:ℝ) 1):
    ContDiffAt ℝ 1 (smoothCompactRadialMomentum ψ) x ∧
      ContDiffAt ℝ 1 (smoothCompactAngularMomentum ψ) x := by
  obtain ⟨R,A⟩:=smooth_compact_chart_partials_contDiff C
  have P:ContDiffAt ℝ 1 (fun y:ℝ×ℝ=>radialWeight y.1) x:=by
    unfold radialWeight ang
    fun_prop (disch:=exact pow_ne_zero _ T.1.ne')
  have W:ContDiffAt ℝ 1 (fun y:ℝ×ℝ=>angularWeight y.1) x:=by
    unfold angularWeight ang
    fun_prop (disch:=exact (mul_pos (sq_pos_of_pos T.1) (ang_pos T)).ne')
  have N:ContDiffAt ℝ 1 (fun y:ℝ×ℝ=>1+y.1^2*(radialWeight y.1*(compactChartPartialR ψ y)^2+
      angularWeight y.1*(compactChartPartialA ψ y)^2)) x:=
    contDiffAt_const.add ((contDiffAt_fst.pow 2).mul ((P.mul (R.contDiffAt.pow 2)).add (W.mul (A.contDiffAt.pow 2))))
  have Q:0<1+x.1^2*(radialWeight x.1*(compactChartPartialR ψ x)^2+
      angularWeight x.1*(compactChartPartialA ψ x)^2):=by
    have P0:0<radialWeight x.1:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
    have W0:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
    positivity
  have D:=N.sqrt Q.ne'
  have D0:(sqrt (1+x.1^2*(radialWeight x.1*(compactChartPartialR ψ x)^2+
      angularWeight x.1*(compactChartPartialA ψ x)^2)))≠0:=(sqrt_pos.mpr Q).ne'
  constructor
  · apply ((P.mul R.contDiffAt).div D D0).congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds T] with y Y
    change y.1∈Ioo (0:ℝ) 1 at Y
    unfold smoothCompactRadialMomentum
    rw [if_pos Y,radialMomentum,actual_nonradial_gram_root_weight_pair Y]
    rfl
  · apply ((W.mul A.contDiffAt).div D D0).congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds T] with y Y
    change y.1∈Ioo (0:ℝ) 1 at Y
    unfold smoothCompactAngularMomentum
    rw [if_pos Y,angularMomentum,actual_nonradial_gram_root_weight_pair Y]
    rfl

theorem smooth_compact_momenta_contDiff {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A : 0<a) (B : b<1) (K : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    ContDiff ℝ 1 (smoothCompactRadialMomentum ψ) ∧ ContDiff ℝ 1 (smoothCompactAngularMomentum ψ) := by
  rw [contDiff_iff_contDiffAt,contDiff_iff_contDiffAt]
  constructor
  · intro x
    by_cases T:x.1∈Ioo (0:ℝ) 1
    · exact (smooth_compact_momenta_contDiff_at_interior C T).1
    · have U:x.1∉Icc a b:=fun Y=>T ⟨A.trans_le Y.1,Y.2.trans_lt B⟩
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_Icc.isOpen_compl.preimage continuous_fst).mem_nhds U] with y Y
      exact (smooth_compact_momenta_outside_support C K Y).1
  · intro x
    by_cases T:x.1∈Ioo (0:ℝ) 1
    · exact (smooth_compact_momenta_contDiff_at_interior C T).2
    · have U:x.1∉Icc a b:=fun Y=>T ⟨A.trans_le Y.1,Y.2.trans_lt B⟩
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_Icc.isOpen_compl.preimage continuous_fst).mem_nhds U] with y Y
      exact (smooth_compact_momenta_outside_support C K Y).2

#print axioms smooth_compact_momenta_contDiff
end AdS4CFT3.DiskQES.Angular
