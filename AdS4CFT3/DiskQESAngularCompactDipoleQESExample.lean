import AdS4CFT3.DiskQESAngularSmoothCompactStateQES
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Explicit smooth compact nonradial exact-QES example
The actual smooth plateau radial bump, centered at
t=1/2 and supported in (1/4,3/4), multiplied by cos φ
gives a genuinely nonradial physical chart graph.
Its actual angular/radial momentum divergence produces
a specified affine, nonuniform state entropy for which
this literal graph satisfies the full periodic nonlinear
QES residual and globally minimizes the full weak
entropy. The state source is inverse-designed from the
actual full nonlinear geometry, not fitted by a
linear or finite angular Galerkin approximation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def compactDipoleBump:ContDiffBump (1/2:ℝ):=
  ⟨1/8,1/4,by norm_num,by norm_num⟩

def compactDipoleChart (α : ℝ) (x : ℝ×ℝ):ℝ:=
  α*compactDipoleBump x.1*cos x.2

theorem compact_dipole_chart_contDiff (α : ℝ):ContDiff ℝ 2 (compactDipoleChart α):=by
  have A:ContDiff ℝ 2 (fun x:ℝ×ℝ=>compactDipoleBump x.1):=compactDipoleBump.contDiff.comp contDiff_fst
  have B:ContDiff ℝ 2 (fun x:ℝ×ℝ=>cos x.2):=contDiff_cos.comp contDiff_snd
  exact (contDiff_const.mul A).mul B

theorem compact_dipole_chart_periodic (α : ℝ):CirclePeriodicGraph (compactChartGraph (compactDipoleChart α)) := by
  intro t φ
  unfold compactChartGraph compactDipoleChart
  rw [cos_add_two_pi]

theorem compact_dipole_chart_support (α : ℝ) (x : ℝ×ℝ)
    (X : x.1∉Icc (1/4:ℝ) (3/4:ℝ)):compactDipoleChart α x=0 := by
  have E:¬(1/4≤x.1 ∧ x.1≤3/4):=X
  have D:compactDipoleBump.rOut≤dist x.1 (1/2:ℝ):=by
    change (1/4:ℝ)≤dist x.1 (1/2)
    rw [Real.dist_eq]
    by_contra! Z
    exact E ⟨by linarith only [(abs_lt.mp Z).1],by linarith only [(abs_lt.mp Z).2]⟩
  unfold compactDipoleChart
  rw [compactDipoleBump.zero_of_le_dist D,mul_zero,zero_mul]

theorem compact_dipole_chart_center_bump_one :
    compactDipoleBump (1/2:ℝ)=1 :=
  compactDipoleBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [compactDipoleBump]))

theorem compact_dipole_chart_true_nonradial {α : ℝ} (A : α≠0):
    compactDipoleChart α (1/2,0)≠compactDipoleChart α (1/2,π) := by
  unfold compactDipoleChart
  rw [compact_dipole_chart_center_bump_one,cos_zero,cos_pi,mul_one,mul_one,mul_neg, mul_one]
  intro E
  exact A (by linarith only [E])

theorem actual_compact_dipole_exact_qes (α : ℝ) {eps : ℝ} (E : 0<eps):
    let C:=compact_dipole_chart_contDiff α
    let P:=compact_dipole_chart_periodic α
    let K:=compact_dipole_chart_support α
    let H:=compact_chart_trial_physical C P (by norm_num : 0<(1/4:ℝ)) (by norm_num : (3/4:ℝ)<1) K
    let S:=smooth_compact_physical_current_model C P (by norm_num : 0<(1/8:ℝ)) (by norm_num : (1/8:ℝ)<1/4)
      (by norm_num : (7/8:ℝ)<1) (by norm_num : (3/4:ℝ)<7/8) (by norm_num : (1/8:ℝ)<7/8) K
    let u:=periodicLeadingVector H P
    exactPeriodicQESResidual H P u (actualCompactCurrentStateForce S eps) eps=0 ∧
    ∀v:periodicPhysicalClosure H P,
      actualExactWeakGeneralizedEntropy H P (actualCompactCurrentStateEntropy S eps) u eps≤
        actualExactWeakGeneralizedEntropy H P (actualCompactCurrentStateEntropy S eps) v eps :=
  actual_smooth_compact_graph_manufactured_state_qes (compact_dipole_chart_contDiff α) (compact_dipole_chart_periodic α)
    (by norm_num : 0<(1/8:ℝ)) (by norm_num : (1/8:ℝ)<1/4)
    (by norm_num : (7/8:ℝ)<1) (by norm_num : (3/4:ℝ)<7/8) (by norm_num : (1/8:ℝ)<7/8)
    (compact_dipole_chart_support α) E

#print axioms actual_compact_dipole_exact_qes
#print axioms compact_dipole_chart_true_nonradial
end AdS4CFT3.DiskQES.Angular
