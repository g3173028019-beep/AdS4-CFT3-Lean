import AdS4CFT3.DiskQESCovariantRadialWeakJacobiStateForce

/-! # Recover the unflipped physical Jacobi equation

Temporal test sign reversal is a Hilbert-space involution,
not a change of the physical Hessian. Thus the exact signed
Lax–Milgram solution also satisfies the original unflipped
Lorentzian normal variation against every genuine weak test.
This gives the physical Hessian response with its original
indefinite signs preserved.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def weakNormalTimeFlip {h:ℝ→ℝ→ℝ} {H:PhysicalFiniteGraph h} {P:CirclePeriodicGraph h}
    (u:WeakNormalHilbert H P):WeakNormalHilbert H P:=
  WithLp.toLp 2 (fun i:Fin 2=>if i=0 then u i else -u i)

theorem weak_normal_time_flip_zero {h:ℝ→ℝ→ℝ} {H:PhysicalFiniteGraph h} {P:CirclePeriodicGraph h}
    (u:WeakNormalHilbert H P):(weakNormalTimeFlip u) 0=u 0:=by rfl

theorem weak_normal_time_flip_one {h:ℝ→ℝ→ℝ} {H:PhysicalFiniteGraph h} {P:CirclePeriodicGraph h}
    (u:WeakNormalHilbert H P):(weakNormalTimeFlip u) 1= -u 1:=by rfl

theorem weak_normal_time_flip_involution {h:ℝ→ℝ→ℝ} {H:PhysicalFiniteGraph h} {P:CirclePeriodicGraph h}
    (u:WeakNormalHilbert H P):weakNormalTimeFlip (weakNormalTimeFlip u)=u:=by
  apply PiLp.ext
  intro i
  fin_cases i
  · change (weakNormalTimeFlip (weakNormalTimeFlip u)) 0=u 0
    rw [weak_normal_time_flip_zero,weak_normal_time_flip_zero]
  · change (weakNormalTimeFlip (weakNormalTimeFlip u)) 1=u 1
    rw [weak_normal_time_flip_one,weak_normal_time_flip_one,neg_neg]

theorem weak_normal_time_flip_components {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (u:WeakNormalHilbert H P) (i:Fin 5):
    weakNormalComponent H P i (weakNormalTimeFlip u)=temporalTestSign i • weakNormalComponent H P i u:=by
  fin_cases i
  · change weakNormalComponent H P 0 (weakNormalTimeFlip u)=temporalTestSign 0 • weakNormalComponent H P 0 u
    rw [weak_normal_component_zero,weak_normal_time_flip_zero,weak_normal_component_zero]
    simp [temporalTestSign]
  · change weakNormalComponent H P 1 (weakNormalTimeFlip u)=temporalTestSign 1 • weakNormalComponent H P 1 u
    rw [weak_normal_component_one,weak_normal_time_flip_zero,weak_normal_component_one]
    simp [temporalTestSign]
  · change weakNormalComponent H P 2 (weakNormalTimeFlip u)=temporalTestSign 2 • weakNormalComponent H P 2 u
    rw [weak_normal_component_two,weak_normal_time_flip_zero,weak_normal_component_two]
    simp [temporalTestSign]
  · change weakNormalComponent H P 3 (weakNormalTimeFlip u)=temporalTestSign 3 • weakNormalComponent H P 3 u
    rw [weak_normal_component_three,weak_normal_time_flip_one,weak_normal_component_three]
    simp [temporalTestSign]
  · change weakNormalComponent H P 4 (weakNormalTimeFlip u)=temporalTestSign 4 • weakNormalComponent H P 4 u
    rw [weak_normal_component_four,weak_normal_time_flip_one,weak_normal_component_four]
    simp [temporalTestSign]

theorem SmallActualCovariantRadialSolution.jacobi_point_jet_time_flip {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (v : SmallRadialWeakNormal S):
    ∀ᵐx ∂diskMeasure,S.jacobiPointJet (weakNormalTimeFlip v) x=scaledTimeFlip (S.jacobiPointJet v x) := by
  have E (i:Fin 5):∀ᵐx ∂diskMeasure, S.jacobiComponent i (weakNormalTimeFlip v) x=
      temporalTestSign i*S.jacobiComponent i v x:=by
    change ∀ᵐx ∂diskMeasure,weakNormalComponent S.finite_graphs.1 S.finite_graphs.2.2.1 i (weakNormalTimeFlip v) x=_
    rw [weak_normal_time_flip_components]
    change ∀ᵐx ∂diskMeasure,(temporalTestSign i • S.jacobiComponent i v) x=temporalTestSign i*S.jacobiComponent i v x
    filter_upwards [Lp.coeFn_smul (temporalTestSign i) (S.jacobiComponent i v)] with x X
    simpa only [Pi.smul_apply,smul_eq_mul] using X
  have J:=Filter.eventually_all.2 E
  filter_upwards [J] with x X
  funext i
  rw [scaled_time_flip_component]
  exact X i

theorem scaled_time_flip_involution (x : ScaledNormalJet):scaledTimeFlip (scaledTimeFlip x)=x := by
  funext i
  rw [scaled_time_flip_component,scaled_time_flip_component]
  unfold temporalTestSign
  split <;> simp

theorem SmallActualCovariantRadialSolution.unflipped_state_jacobi_equation {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F G : DiskGradientL2) (v : SmallRadialWeakNormal S):
    (∫x,radialScaledHessianPair x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
      (radialClosedHeightExtension S.timeSlope x.1) (S.jacobiPointJet (S.stateJacobiResponse F G) x)
       (S.jacobiPointJet v x) ∂diskMeasure)+
      inner ℝ F (periodicHeightOperator S.finite_graphs.1 S.finite_graphs.2.2.1 (v 0))+
        inner ℝ G (periodicHeightOperator S.finite_graphs.1 S.finite_graphs.2.2.1 (v 1))=0 := by
  have E:=S.state_jacobi_response_equation F G (weakNormalTimeFlip v)
  rw [weak_normal_time_flip_zero,weak_normal_time_flip_one,map_neg,inner_neg_right,sub_neg_eq_add] at E
  have K:(∫x,radialScaledHessianPair x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
      (radialClosedHeightExtension S.timeSlope x.1) (S.jacobiPointJet (S.stateJacobiResponse F G) x)
       (scaledTimeFlip (S.jacobiPointJet (weakNormalTimeFlip v) x)) ∂diskMeasure)=
      ∫x,radialScaledHessianPair x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
      (radialClosedHeightExtension S.timeSlope x.1) (S.jacobiPointJet (S.stateJacobiResponse F G) x)
       (S.jacobiPointJet v x) ∂diskMeasure := by
    apply integral_congr_ae
    filter_upwards [S.jacobi_point_jet_time_flip v] with x X
    rw [X,scaled_time_flip_involution]
  rwa [K] at E

theorem SmallActualCovariantRadialSolution.unflipped_jacobi_integrable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u v : SmallRadialWeakNormal S):
    Integrable (fun x=>radialScaledHessianPair x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
      (radialClosedHeightExtension S.timeSlope x.1) (S.jacobiPointJet u x) (S.jacobiPointJet v x)) diskMeasure := by
  apply (S.signed_weak_jacobi_integrable u (weakNormalTimeFlip v)).congr
  filter_upwards [S.jacobi_point_jet_time_flip v] with x X
  rw [X,scaled_time_flip_involution]

#print axioms SmallActualCovariantRadialSolution.unflipped_state_jacobi_equation
end AdS4CFT3.DiskQES.Covariant
