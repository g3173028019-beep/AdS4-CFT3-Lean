import AdS4CFT3.DiskQESCovariantRadialSmallExistence

/-! # Real radial profiles and exact Hamilton differential equations

The small fixed point is not just an abstract pair of functions.
It reconstructs true anchored spatial and temporal graph heights
by prefix integration, and two actual unnormalized radial currents
with exact prescribed Euler source and height-backreaction laws.
All six functions are continuous on the closed physical interval;
the two graph heights and two currents have the stated genuine
strong first derivatives in the open chart. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem radial_closed_prefix_derivative (f : RadialClosedHeight) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (radialClosedHeightExtension (radialClosedPrefix f)) (radialClosedHeightExtension f t) t := by
  have C:=radial_closed_height_extension_continuous f
  have E:=intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 0 t)
    C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
  apply E.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with s S
  rw [radial_closed_height_extension_eq _ (Ioo_subset_Icc_self S)]
  rfl

theorem radial_closed_tail_actual_derivative (f : RadialClosedHeight) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (fun s=>(1-s)*radialClosedHeightExtension (radialClosedTailAverage f) s) (-radialClosedHeightExtension f t) t := by
  have C:=radial_closed_height_extension_continuous f
  have E:=intervalIntegral.integral_hasDerivAt_left (C.intervalIntegrable t 1)
    C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
  apply E.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with s S
  rw [radial_closed_height_extension_eq _ (Ioo_subset_Icc_self S)]
  exact radial_closed_tail_identity f ⟨s,Ioo_subset_Icc_self S⟩

theorem radial_closed_tail_normalized_differentiable (f : RadialClosedHeight) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    DifferentiableAt ℝ (radialClosedHeightExtension (radialClosedTailAverage f)) t := by
  have E: DifferentiableAt ℝ (fun s=> (1-s)*radialClosedHeightExtension (radialClosedTailAverage f) s) t:=
    (radial_closed_tail_actual_derivative f T).differentiableAt
  have H: DifferentiableAt ℝ (fun s:ℝ=>1-s) t:=by fun_prop
  apply (E.div H (by linarith only [T.2])).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with s S
  change radialClosedHeightExtension (radialClosedTailAverage f) s=
    (1-s)*radialClosedHeightExtension (radialClosedTailAverage f) s/(1-s)
  have N:1-s≠0:=by linarith only [S.2]
  field_simp [N]

structure SmallActualCovariantRadialSolution (Fs Ft : RadialClosedHeight) where
  pair : CovariantRadialBox
  sourceSmall : ‖Fs‖≤1/32
  temporalSmall : ‖Ft‖≤1/16
  fixed : radialSmallResponse pair (radialClosedTailAverage Ft) Fs=pair.1

def SmallActualCovariantRadialSolution.timeNorm {Fs Ft : RadialClosedHeight}
    (_ : SmallActualCovariantRadialSolution Fs Ft):RadialClosedHeight:=radialClosedTailAverage Ft

def SmallActualCovariantRadialSolution.spaceSlope {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):RadialClosedHeight:=
  radialSmallSpatialMap S.pair S.timeNorm

def SmallActualCovariantRadialSolution.timeSlope {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):RadialClosedHeight:=
  radialSmallTemporalMap S.pair S.timeNorm

def SmallActualCovariantRadialSolution.height {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):ℝ→ℝ:=radialClosedHeightExtension S.pair.1.1

def SmallActualCovariantRadialSolution.time {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):ℝ→ℝ:=
  radialClosedHeightExtension (radialClosedPrefix S.timeSlope)

def SmallActualCovariantRadialSolution.Js {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t : ℝ):ℝ:=
  (1-t)*radialClosedHeightExtension S.pair.1.2 t

def SmallActualCovariantRadialSolution.Jt {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t : ℝ):ℝ:=
  (1-t)*radialClosedHeightExtension S.timeNorm t

theorem exists_small_actual_covariant_radial_solution (Fs Ft : RadialClosedHeight)
    (S : ‖Fs‖≤1/32) (T : ‖Ft‖≤1/16):
    Nonempty (SmallActualCovariantRadialSolution Fs Ft) := by
  obtain ⟨v,V,_⟩:=actual_radial_covariant_small_source_fixedpoint Fs Ft S T
  exact ⟨⟨v,S,T,V⟩⟩

theorem SmallActualCovariantRadialSolution.fixed_components {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    radialClosedPrefix S.spaceSlope=S.pair.1.1 ∧
    -radialClosedTailAverage (radialSmallBackreaction S.pair S.timeNorm+Fs)=S.pair.1.2 :=
  ⟨congrArg Prod.fst S.fixed,congrArg Prod.snd S.fixed⟩

theorem SmallActualCovariantRadialSolution.height_derivatives {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt S.height (radialClosedHeightExtension S.spaceSlope t) t ∧
    HasDerivAt S.time (radialClosedHeightExtension S.timeSlope t) t := by
  unfold height time
  rw [←S.fixed_components.1]
  exact ⟨radial_closed_prefix_derivative _ T, radial_closed_prefix_derivative _ T⟩

theorem SmallActualCovariantRadialSolution.anchored {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    S.height 0=0 ∧ S.time 0=0 ∧ S.Js 1=0 ∧ S.Jt 1=0 := by
  have T:(0:ℝ)∈Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  unfold height time Js Jt
  rw [←S.fixed_components.1,radial_closed_height_extension_eq _ T,radial_closed_height_extension_eq _ T]
  simp [radialClosedPrefix]

theorem SmallActualCovariantRadialSolution.tail_derivatives {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt S.Js (radialClosedHeightExtension S.timeSlope t*S.Jt t+
      radialClosedHeightExtension Fs t) t ∧
    HasDerivAt S.Jt (-radialClosedHeightExtension Ft t) t := by
  have T0:=Ioo_subset_Icc_self T
  let f:=radialSmallBackreaction S.pair S.timeNorm+Fs
  have E:HasDerivAt (fun t=> -( (1-t)*radialClosedHeightExtension (radialClosedTailAverage f) t))
    (- -radialClosedHeightExtension f t) t:=(radial_closed_tail_actual_derivative f T).neg
  have E1:S.Js=(fun t=> -((1-t)*radialClosedHeightExtension (radialClosedTailAverage f) t)):=by
    funext s
    unfold Js
    rw [←S.fixed_components.2]
    change (1-s)*(-radialClosedHeightExtension (radialClosedTailAverage f) s)=-_
    ring
  have E2:radialClosedHeightExtension f t=
      radialClosedHeightExtension S.timeSlope t*S.Jt t+radialClosedHeightExtension Fs t:=by
    unfold f Jt
    rw [radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0,
      radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0]
    change radialSmallTemporalMap S.pair S.timeNorm ⟨t,T0⟩*((1-t)*S.timeNorm ⟨t,T0⟩)+Fs ⟨t,T0⟩=_
    rfl
  rw [neg_neg,E2,←E1] at E
  exact ⟨E,radial_closed_tail_actual_derivative Ft T⟩

theorem SmallActualCovariantRadialSolution.actual_inverse {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    let p:=deriv S.height t
    let a:=deriv S.time t
    0<radialCovariantDet t (S.height t) p a ∧
    radialCovariantSpatialCurrent t (S.height t) p a=S.Js t ∧
    radialCovariantTemporalCurrent t (S.height t) p a=S.Jt t := by
  dsimp only
  have E:=S.height_derivatives T
  rw [E.1.deriv,E.2.deriv]
  have T0:=Ioo_subset_Icc_self T
  rw [show S.height t=radialClosedHeightExtension S.pair.1.1 t from rfl,radial_closed_height_extension_eq _ T0]
  unfold Js Jt
  rw [radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0,
    radial_closed_height_extension_eq _ T0,radial_closed_height_extension_eq _ T0]
  exact radial_normalized_spacelike_inverse T ((radial_small_box_bounds S.pair ⟨t,T0⟩).2.trans (by norm_num))

#print axioms SmallActualCovariantRadialSolution.tail_derivatives
#print axioms SmallActualCovariantRadialSolution.actual_inverse
end AdS4CFT3.DiskQES.Covariant
