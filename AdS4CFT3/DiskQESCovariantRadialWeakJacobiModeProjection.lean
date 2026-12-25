import AdS4CFT3.DiskQESCovariantRadialWeakCompactModeVector

/-! # Exact physical weak Jacobi projection on actual compact mode pairs

Every smooth compact radial pair times an integer angular
phase is a genuine finite physical two-normal energy test.
The exact integrated unflipped Jacobi pairing of two such
physical tests reduces by the actual product measure to
the derived radial form. Thus mode orthogonality and the
normalization of the full physical area Hessian hold on
the original periodic physical space, not a separate
postulated harmonic mode model.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.phase_jacobi_pair_of_ae {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {g k g' k':ℝ→ℝ}
    (G:ContDiff ℝ 2 g) (K:ContDiff ℝ 2 k) (G':ContDiff ℝ 2 g') (K':ContDiff ℝ 2 k')
    (q n:ℕ) (β γ:ℝ) (u v:SmallRadialWeakNormal S)
    (U:∀ᵐx ∂diskMeasure,S.jacobiPointJet u x=actualScaledNormalJet (compactPhaseTrial q β g) (compactPhaseTrial q β k) x)
    (V:∀ᵐx ∂diskMeasure,S.jacobiPointJet v x=actualScaledNormalJet (compactPhaseTrial n γ g') (compactPhaseTrial n γ k') x):
    S.physicalJacobiPair u v=
      ∫t in Ioo (0:ℝ) 1,
        radialModeJacobiDensity t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
          (radialClosedHeightExtension S.timeSlope t) g k g' k'*phasedCosineFactor q n β γ+
        angularModeJacobiDensity t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
          (radialClosedHeightExtension S.timeSlope t) q n g k g' k'*phasedSineFactor q n β γ := by
  let j:=fun x:ℝ×ℝ=>actualPhaseJacobiDensity x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
      (radialClosedHeightExtension S.timeSlope x.1) q n β γ g k g' k' x.2
  have E:(fun x=>radialScaledHessianPair x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
      (radialClosedHeightExtension S.timeSlope x.1) (S.jacobiPointJet u x) (S.jacobiPointJet v x))=ᵐ[diskMeasure] j:=by
    filter_upwards [U,V] with x X Y
    rw [X,Y]
    rfl
  have I:Integrable j diskMeasure:=(S.unflipped_jacobi_integrable u v).congr E
  have J:Integrable j ((volume.restrict (Ioo (0:ℝ) 1)).prod fullCircleVolume):=I
  calc
    S.physicalJacobiPair u v=∫x,j x ∂diskMeasure:=integral_congr_ae E
    _=∫t in Ioo (0:ℝ) 1,∫φ in Ioc (0:ℝ) (2*π),j (t,φ):=integral_prod _ J
    _=_:=setIntegral_congr_fun measurableSet_Ioo (fun t _=>
      actual_phase_jacobi_angular_integral G K G' K' t (S.height t)
        (radialClosedHeightExtension S.spaceSlope t) (radialClosedHeightExtension S.timeSlope t) q n β γ)

theorem SmallActualCovariantRadialSolution.compact_modes_physical_jacobi_integral {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {g k g' k':ℝ→ℝ}
    (G:ContDiff ℝ 2 g) (K:ContDiff ℝ 2 k) (G':ContDiff ℝ 2 g') (K':ContDiff ℝ 2 k')
    {a b:ℝ} (A:0<a) (B:b<1) (Zg:∀t∉Icc a b,g t=0) (Zk:∀t∉Icc a b,k t=0)
    (Zg':∀t∉Icc a b,g' t=0) (Zk':∀t∉Icc a b,k' t=0) (q n:ℕ) (β γ:ℝ):
    S.physicalJacobiPair (S.compactModeJacobiVector G K A B Zg Zk q β)
        (S.compactModeJacobiVector G' K' A B Zg' Zk' n γ)=
      ∫t in Ioo (0:ℝ) 1,
        radialModeJacobiDensity t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
          (radialClosedHeightExtension S.timeSlope t) g k g' k'*phasedCosineFactor q n β γ+
        angularModeJacobiDensity t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
          (radialClosedHeightExtension S.timeSlope t) q n g k g' k'*phasedSineFactor q n β γ :=
  S.phase_jacobi_pair_of_ae G K G' K' q n β γ _ _
    (S.compact_mode_jacobi_jet G K A B Zg Zk q β)
    (S.compact_mode_jacobi_jet G' K' A B Zg' Zk' n γ)

theorem SmallActualCovariantRadialSolution.compact_modes_jacobi_orthogonal {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {g k g' k':ℝ→ℝ}
    (G:ContDiff ℝ 2 g) (K:ContDiff ℝ 2 k) (G':ContDiff ℝ 2 g') (K':ContDiff ℝ 2 k')
    {a b:ℝ} (A:0<a) (B:b<1) (Zg:∀t∉Icc a b,g t=0) (Zk:∀t∉Icc a b,k t=0)
    (Zg':∀t∉Icc a b,g' t=0) (Zk':∀t∉Icc a b,k' t=0) (q n:ℕ) (β γ:ℝ)
    (O:q≠n):
    S.physicalJacobiPair (S.compactModeJacobiVector G K A B Zg Zk q β)
        (S.compactModeJacobiVector G' K' A B Zg' Zk' n γ)=0:=by
  rw [S.compact_modes_physical_jacobi_integral G K G' K' A B Zg Zk Zg' Zk']
  simp [phasedCosineFactor,phasedSineFactor,O]

theorem SmallActualCovariantRadialSolution.compact_same_mode_jacobi_radial_form {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {g k g' k':ℝ→ℝ}
    (G:ContDiff ℝ 2 g) (K:ContDiff ℝ 2 k) (G':ContDiff ℝ 2 g') (K':ContDiff ℝ 2 k')
    {a b:ℝ} (A:0<a) (B:b<1) (Zg:∀t∉Icc a b,g t=0) (Zk:∀t∉Icc a b,k t=0)
    (Zg':∀t∉Icc a b,g' t=0) (Zk':∀t∉Icc a b,k' t=0) (q:ℕ) (β:ℝ) (Q:0<q):
    S.physicalJacobiPair (S.compactModeJacobiVector G K A B Zg Zk q β)
        (S.compactModeJacobiVector G' K' A B Zg' Zk' q β)=
      π*(∫t in Ioo (0:ℝ) 1,
        radialModeJacobiDensity t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
          (radialClosedHeightExtension S.timeSlope t) g k g' k'+
        angularModeJacobiDensity t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
          (radialClosedHeightExtension S.timeSlope t) q q g k g' k') := by
  rw [S.compact_modes_physical_jacobi_integral G K G' K' A B Zg Zk Zg' Zk']
  simp only [phasedCosineFactor,phasedSineFactor,ite_true,Q.ne',ite_false,sub_self,cos_zero,mul_one]
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun t=>by ring

#print axioms SmallActualCovariantRadialSolution.compact_same_mode_jacobi_radial_form
end AdS4CFT3.DiskQES.Covariant
