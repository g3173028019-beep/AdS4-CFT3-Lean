import AdS4CFT3.DiskQESCovariantRadialWeakJacobiModeMoments

/-! # Literal state source work in the coupled radial moment equation

For a genuine compact mode test the two reconstructed
height vectors coincide with the original classical
physical heights. Pairing arbitrary measured sources
therefore gives their literal full-circle cosine moments
times the radial tests. No source symmetry is assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem measured_compact_phase_height_work {g:ℝ→ℝ} (G:ContDiff ℝ 2 g) {a b:ℝ}
    (A:0<a) (B:b<1) (Z:∀t∉Icc a b,g t=0) (q:ℕ) (β:ℝ) (F:DiskGradientL2):
    inner ℝ F (diskPhysicalHeightL2 (compact_phase_trial_physical G A B Z q β).1)=
      ∫t in Ioo (0:ℝ) 1,g t*weakPointwiseCosMoment F q β t:=by
  let P:=(compact_phase_trial_physical G A B Z q β).1
  have E:=actual_L2_inner_real (Lp.memLp F) (physical_graph_height_memLp P)
  rw [Lp.toLp_coeFn] at E
  change inner ℝ F (diskPhysicalHeightL2 P)=
      ∫x,F x*measuredGraphHeight (compactPhaseTrial q β g) x ∂diskMeasure at E
  have I:Integrable (fun x=>F x*measuredGraphHeight (compactPhaseTrial q β g) x)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod fullCircleVolume):=
    (Lp.memLp F).integrable_mul (physical_graph_height_memLp P)
  calc
    inner ℝ F (diskPhysicalHeightL2 (compact_phase_trial_physical G A B Z q β).1)=
        ∫x,F x*measuredGraphHeight (compactPhaseTrial q β g) x ∂diskMeasure:=E
    _=∫t in Ioo (0:ℝ) 1,∫φ in Ioc (0:ℝ) (2*π),F (t,φ)*measuredGraphHeight (compactPhaseTrial q β g) (t,φ):=integral_prod _ I
    _=_:=by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t _
      change (∫φ in Ioc (0:ℝ) (2*π),F (t,φ)*measuredGraphHeight (compactPhaseTrial q β g) (t,φ))=
        g t*weakPointwiseCosMoment F q β t
      have J:(fun φ=>F (t,φ)*measuredGraphHeight (compactPhaseTrial q β g) (t,φ))=
          fun φ=>g t*(F (t,φ)*cos ((q:ℝ)*φ+β)):=by
        funext φ
        unfold measuredGraphHeight compactPhaseTrial
        ring
      rw [J,integral_const_mul]
      rfl

theorem SmallActualCovariantRadialSolution.compact_mode_state_height_work {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {g k:ℝ→ℝ} (G:ContDiff ℝ 2 g) (K:ContDiff ℝ 2 k)
    {a b:ℝ} (A:0<a) (B:b<1) (Zg:∀t∉Icc a b,g t=0) (Zk:∀t∉Icc a b,k t=0)
    (q:ℕ) (β:ℝ) (F J:DiskGradientL2):
    S.stateJacobiWork F J (S.compactModeJacobiVector G K A B Zg Zk q β)=
      (∫t in Ioo (0:ℝ) 1,g t*weakPointwiseCosMoment F q β t)+
      ∫t in Ioo (0:ℝ) 1,k t*weakPointwiseCosMoment J q β t:=by
  let u:=S.compactModeJacobiVector G K A B Zg Zk q β
  have R:periodicHeightOperator S.finite_graphs.1 S.finite_graphs.2.2.1 (u 0)=
      diskPhysicalHeightL2 (compact_phase_trial_physical G A B Zg q β).1:=
    periodic_height_operator_actual S.finite_graphs.1 S.finite_graphs.2.2.1
      (compact_phase_trial_physical G A B Zg q β).1 (compact_phase_trial_physical G A B Zg q β).2
  have T:periodicHeightOperator S.finite_graphs.1 S.finite_graphs.2.2.1 (u 1)=
      diskPhysicalHeightL2 (compact_phase_trial_physical K A B Zk q β).1:=
    periodic_height_operator_actual S.finite_graphs.1 S.finite_graphs.2.2.1
      (compact_phase_trial_physical K A B Zk q β).1 (compact_phase_trial_physical K A B Zk q β).2
  change S.stateJacobiWork F J u=_
  unfold SmallActualCovariantRadialSolution.stateJacobiWork
  rw [R,T,measured_compact_phase_height_work G A B Zg q β F,measured_compact_phase_height_work K A B Zk q β J]

theorem SmallActualCovariantRadialSolution.actual_weak_jacobi_mode_equation {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀v,S.physicalJacobiPair u v+S.stateJacobiWork F J v=0)
    {g k:ℝ→ℝ} (G:ContDiff ℝ 2 g) (K:ContDiff ℝ 2 k) {a b:ℝ} (A:0<a) (B:b<1)
    (Zg:∀t∉Icc a b,g t=0) (Zk:∀t∉Icc a b,k t=0) (q:ℕ) (β:ℝ):
    (∫t in Ioo (0:ℝ) 1,
        radialScaledHessianPair t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
          (radialClosedHeightExtension S.timeSlope t) (S.weakJacobiCosMoments u q β t) (actualModeRadialJet g k t)+
        radialScaledHessianPair t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
          (radialClosedHeightExtension S.timeSlope t) (S.weakJacobiSinMoments u q β t) (actualModeAngularJet q g k t))+
      (∫t in Ioo (0:ℝ) 1,g t*weakPointwiseCosMoment F q β t)+
      (∫t in Ioo (0:ℝ) 1,k t*weakPointwiseCosMoment J q β t)=0:=by
  have R:=E (S.compactModeJacobiVector G K A B Zg Zk q β)
  rw [S.weak_jacobi_compact_mode_moment_pair u G K A B Zg Zk q β,
    S.compact_mode_state_height_work G K A B Zg Zk q β F J] at R
  linarith only [R]

theorem SmallActualCovariantRadialSolution.actual_state_response_mode_equation {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F J:DiskGradientL2)
    {g k:ℝ→ℝ} (G:ContDiff ℝ 2 g) (K:ContDiff ℝ 2 k) {a b:ℝ} (A:0<a) (B:b<1)
    (Zg:∀t∉Icc a b,g t=0) (Zk:∀t∉Icc a b,k t=0) (q:ℕ) (β:ℝ):
    let u:=S.stateJacobiResponse F J
    (∫t in Ioo (0:ℝ) 1,
        radialScaledHessianPair t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
          (radialClosedHeightExtension S.timeSlope t) (S.weakJacobiCosMoments u q β t) (actualModeRadialJet g k t)+
        radialScaledHessianPair t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
          (radialClosedHeightExtension S.timeSlope t) (S.weakJacobiSinMoments u q β t) (actualModeAngularJet q g k t))+
      (∫t in Ioo (0:ℝ) 1,g t*weakPointwiseCosMoment F q β t)+
      (∫t in Ioo (0:ℝ) 1,k t*weakPointwiseCosMoment J q β t)=0 := by
  apply S.actual_weak_jacobi_mode_equation (S.stateJacobiResponse F J) F J _ G K A B Zg Zk q β
  intro v
  rw [S.state_jacobi_physical_work,neg_add_cancel]

#print axioms SmallActualCovariantRadialSolution.actual_state_response_mode_equation
end AdS4CFT3.DiskQES.Covariant
