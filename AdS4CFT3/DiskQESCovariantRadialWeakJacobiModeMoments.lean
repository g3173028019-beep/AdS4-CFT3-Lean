import AdS4CFT3.DiskQESCovariantRadialJacobiMomentIntegral

/-! # Actual arbitrary weak solution Fourier moments

Integrate all five measured component representatives
against actual full-circle trigonometric functions.
Fubini provides genuine integrable angular slices almost
everywhere. The original complete weak Hessian paired with
every compact mode test is thereby exactly the radial
moment Hessian form. The solution itself is not assumed
to be a pure harmonic or to have any smooth angular
representative.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

def SmallActualCovariantRadialSolution.weakJacobiCosMoments {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β t:ℝ):
    ScaledNormalJet :=
  fun i=>weakPointwiseCosMoment (S.jacobiComponent i u) q β t

def SmallActualCovariantRadialSolution.weakJacobiSinMoments {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β t:ℝ):
    ScaledNormalJet :=
  fun i=>weakPointwiseSinMoment (S.jacobiComponent i u) q β t

theorem SmallActualCovariantRadialSolution.weak_jacobi_component_slices {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S):
    ∀ᵐt ∂volume.restrict (Ioo (0:ℝ) 1),∀i:Fin 5,
      Integrable (fun φ=>S.jacobiComponent i u (t,φ)) fullCircleVolume := by
  apply Filter.eventually_all.2
  intro i
  have I:Integrable (fun x=>S.jacobiComponent i u x) diskMeasure:=(Lp.memLp (S.jacobiComponent i u)).integrable (by norm_num)
  exact I.prod_right_ae

theorem SmallActualCovariantRadialSolution.weak_jacobi_weighted_slices {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β:ℝ):
    ∀ᵐt ∂volume.restrict (Ioo (0:ℝ) 1),
      (∀i:Fin 5,Integrable (fun φ=>S.jacobiComponent i u (t,φ)*cos ((q:ℝ)*φ+β)) fullCircleVolume) ∧
      (∀i:Fin 5,Integrable (fun φ=>S.jacobiComponent i u (t,φ)*sin ((q:ℝ)*φ+β)) fullCircleVolume) := by
  have C:Continuous (fun φ:ℝ=>cos ((q:ℝ)*φ+β)):=by fun_prop
  have A:Continuous (fun φ:ℝ=>sin ((q:ℝ)*φ+β)):=by fun_prop
  filter_upwards [S.weak_jacobi_component_slices u] with t T
  constructor
  · intro i
    apply (T i).norm.mono' ((T i).aestronglyMeasurable.mul C.aestronglyMeasurable)
    exact ae_of_all _ fun φ=>by
      change ‖S.jacobiComponent i u (t,φ)*cos ((q:ℝ)*φ+β)‖≤‖S.jacobiComponent i u (t,φ)‖
      rw [norm_mul,Real.norm_eq_abs (cos _)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one _) (norm_nonneg (S.jacobiComponent i u (t,φ)))
  · intro i
    apply (T i).norm.mono' ((T i).aestronglyMeasurable.mul A.aestronglyMeasurable)
    exact ae_of_all _ fun φ=>by
      change ‖S.jacobiComponent i u (t,φ)*sin ((q:ℝ)*φ+β)‖≤‖S.jacobiComponent i u (t,φ)‖
      rw [norm_mul,Real.norm_eq_abs (sin _)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_sin_le_one _) (norm_nonneg (S.jacobiComponent i u (t,φ)))

theorem SmallActualCovariantRadialSolution.weak_jacobi_compact_mode_moment_pair {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) {g k:ℝ→ℝ}
    (G:ContDiff ℝ 2 g) (K:ContDiff ℝ 2 k) {a b:ℝ} (A:0<a) (B:b<1)
    (Zg:∀t∉Icc a b,g t=0) (Zk:∀t∉Icc a b,k t=0) (q:ℕ) (β:ℝ):
    S.physicalJacobiPair u (S.compactModeJacobiVector G K A B Zg Zk q β)=
      ∫t in Ioo (0:ℝ) 1,
        radialScaledHessianPair t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
          (radialClosedHeightExtension S.timeSlope t) (S.weakJacobiCosMoments u q β t) (actualModeRadialJet g k t)+
        radialScaledHessianPair t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
          (radialClosedHeightExtension S.timeSlope t) (S.weakJacobiSinMoments u q β t) (actualModeAngularJet q g k t):=by
  let v:=S.compactModeJacobiVector G K A B Zg Zk q β
  let j:=fun x:ℝ×ℝ=>radialScaledHessianPair x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
      (radialClosedHeightExtension S.timeSlope x.1) (S.jacobiPointJet u x)
      (cos ((q:ℝ)*x.2+β) • actualModeRadialJet g k x.1+
        sin ((q:ℝ)*x.2+β) • actualModeAngularJet q g k x.1)
  have E:(fun x=>radialScaledHessianPair x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
      (radialClosedHeightExtension S.timeSlope x.1) (S.jacobiPointJet u x) (S.jacobiPointJet v x))=ᵐ[diskMeasure] j:=by
    filter_upwards [S.compact_mode_jacobi_jet G K A B Zg Zk q β] with x X
    change S.jacobiPointJet v x=actualScaledNormalJet (compactPhaseTrial q β g) (compactPhaseTrial q β k) x at X
    rw [X,actual_scaled_normal_phase_jet G K]
  have I:Integrable j diskMeasure:=(S.unflipped_jacobi_integrable u v).congr E
  have J:Integrable j ((volume.restrict (Ioo (0:ℝ) 1)).prod fullCircleVolume):=I
  change S.physicalJacobiPair u v=_
  calc
    S.physicalJacobiPair u v=∫x,j x ∂diskMeasure:=integral_congr_ae E
    _=∫t in Ioo (0:ℝ) 1,∫φ in Ioc (0:ℝ) (2*π),j (t,φ):=integral_prod _ J
    _=_:=by
      apply integral_congr_ae
      filter_upwards [S.weak_jacobi_weighted_slices u q β] with t T
      exact radial_jacobi_two_weight_moment_integral t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
        (radialClosedHeightExtension S.timeSlope t) (fun i φ=>S.jacobiComponent i u (t,φ))
        (fun φ=>cos ((q:ℝ)*φ+β)) (fun φ=>sin ((q:ℝ)*φ+β))
        (actualModeRadialJet g k t) (actualModeAngularJet q g k t) T.1 T.2

#print axioms SmallActualCovariantRadialSolution.weak_jacobi_compact_mode_moment_pair
end AdS4CFT3.DiskQES.Covariant
