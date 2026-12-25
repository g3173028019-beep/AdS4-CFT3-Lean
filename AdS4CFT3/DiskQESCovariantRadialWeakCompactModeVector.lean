import AdS4CFT3.DiskQESCovariantRadialJacobiModeIntegral

/-! # Genuine complete weak vectors of actual compact periodic normal mode pairs -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def SmallActualCovariantRadialSolution.compactModeJacobiVector {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {g k:ℝ→ℝ} (G:ContDiff ℝ 2 g) (K:ContDiff ℝ 2 k)
    {a b:ℝ} (A:0<a) (B:b<1) (Zg:∀t∉Icc a b,g t=0) (Zk:∀t∉Icc a b,k t=0) (q:ℕ) (β:ℝ):
    SmallRadialWeakNormal S :=
  S.actualJacobiPair (compact_phase_trial_physical G A B Zg q β).1
    (compact_phase_trial_physical G A B Zg q β).2 (compact_phase_trial_physical K A B Zk q β).1
    (compact_phase_trial_physical K A B Zk q β).2

theorem SmallActualCovariantRadialSolution.compact_mode_jacobi_jet {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {g k:ℝ→ℝ} (G:ContDiff ℝ 2 g) (K:ContDiff ℝ 2 k)
    {a b:ℝ} (A:0<a) (B:b<1) (Zg:∀t∉Icc a b,g t=0) (Zk:∀t∉Icc a b,k t=0) (q:ℕ) (β:ℝ):
    ∀ᵐx ∂diskMeasure,S.jacobiPointJet (S.compactModeJacobiVector G K A B Zg Zk q β) x=
      actualScaledNormalJet (compactPhaseTrial q β g) (compactPhaseTrial q β k) x :=
  actual_weak_normal_pair_components S.finite_graphs.1 S.finite_graphs.2.2.1
    (compact_phase_trial_physical G A B Zg q β).1 (compact_phase_trial_physical G A B Zg q β).2
    (compact_phase_trial_physical K A B Zk q β).1 (compact_phase_trial_physical K A B Zk q β).2


#print axioms SmallActualCovariantRadialSolution.compact_mode_jacobi_jet
end AdS4CFT3.DiskQES.Covariant
