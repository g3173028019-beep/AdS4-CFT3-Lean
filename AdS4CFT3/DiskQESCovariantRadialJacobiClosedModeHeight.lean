import AdS4CFT3.DiskQESCovariantRadialJacobiZeroModeAxisHeight
import AdS4CFT3.DiskQESAngularStateClosedModeHeight

/-! # Closed physical height modes of the genuine coupled Jacobi response

For every normal, every integer frequency and every real
phase the true measured response height has a single
continuous closed radial representative. Both UV traces
vanish; positive frequencies have zero axis height, while
the zero frequencies retain their derived finite axis
values. The closed extension preserves actual measured
height and unweighted radial derivative, global interior
C¹ regularity, and the full measured physical mode energy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.global_actual_state_jacobi_mode_axis_trace {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F J:DiskGradientL2) (i:Fin 2) (q:ℕ) (β:ℝ):
    let u:=S.stateJacobiResponse F J
    ∃v:ℝ→ℝ,∃axis:ℝ,
      GlobalMeasuredC1Mode (S.jacobiHeightMoment u i q β) (S.jacobiHeightRadialMoment u i q β) v ∧
      Tendsto v (𝓝[<] (1:ℝ)) (𝓝 axis) ∧ (0<q→axis=0):=by
  dsimp only
  by_cases Z:q=0
  · subst q
    obtain ⟨v,w,l,m,V,W,L,M,_,_⟩:=S.actual_state_jacobi_zero_mode_finite_axis_height F J β
    fin_cases i
    · exact ⟨v,l,V,L,fun X=>by omega⟩
    · exact ⟨w,m,W,M,fun X=>by omega⟩
  · obtain ⟨v,V,_,_,_,L⟩:=S.global_actual_state_jacobi_positive_mode_axis F J i q β (Nat.pos_of_ne_zero Z)
    exact ⟨v,0,V,L,fun _=>rfl⟩

theorem closed_measured_C1_mode_extension {f g v:ℝ→ℝ} (V:GlobalMeasuredC1Mode f g v) (axis:ℝ):
    GlobalMeasuredC1Mode f g (closedStateModeHeight v axis):=by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [V.measured,ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t E T
    exact (closed_state_mode_height_interior T).trans E
  · filter_upwards [V.derivative,ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t E T
    exact (closed_state_mode_height_derivative T).trans E
  · intro t T
    have L:closedStateModeHeight v axis=ᶠ[𝓝 t] v:=by
      filter_upwards [Ioo_mem_nhds T.1 T.2] with z Z
      exact closed_state_mode_height_interior Z
    have M:deriv (closedStateModeHeight v axis)=ᶠ[𝓝 t] deriv v:=by
      filter_upwards [Ioo_mem_nhds T.1 T.2] with z Z
      exact closed_state_mode_height_derivative Z
    exact ⟨(V.C1 t T).1.congr_of_eventuallyEq L,(V.C1 t T).2.congr_of_eventuallyEq M⟩

theorem SmallActualCovariantRadialSolution.actual_state_jacobi_closed_mode_height {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F J:DiskGradientL2) (i:Fin 2) (q:ℕ) (β:ℝ):
    let u:=S.stateJacobiResponse F J
    ∃v:ℝ→ℝ,Continuous v ∧ v 0=0 ∧ (0<q→v 1=0) ∧
      GlobalMeasuredC1Mode (S.jacobiHeightMoment u i q β) (S.jacobiHeightRadialMoment u i q β) v ∧
      IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume ∧
      IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume ∧
      IntegrableOn (fun t=>(v t)^2) (Ioo (0:ℝ) 1) volume ∧
      (∀t∈Ioo (0:ℝ) (1/2),v t^2≤(2*π)*‖u i‖^2*(4/9)*t^3) := by
  dsimp only
  let u:=S.stateJacobiResponse F J
  obtain ⟨v,axis,V,A,Z⟩:=S.global_actual_state_jacobi_mode_axis_trace F J i q β
  obtain ⟨_,_,_,_,L⟩:=S.global_actual_jacobi_height_mode_energy u i q β V
  let w:=closedStateModeHeight v axis
  have WC:Continuous w:=closed_state_mode_height_continuous
    (fun t T=>(V.C1 t T).1.continuousAt) L A
  have W:=closed_measured_C1_mode_extension V axis
  have E:=S.global_actual_jacobi_height_mode_energy u i q β W
  refine ⟨w,WC,?_,?_,W,E.1,E.2.1,E.2.2.1,E.2.2.2.1⟩
  · simp [w,closedStateModeHeight]
  · intro Q
    simp [w,closedStateModeHeight,Z Q]

#print axioms SmallActualCovariantRadialSolution.actual_state_jacobi_closed_mode_height
end AdS4CFT3.DiskQES.Covariant
