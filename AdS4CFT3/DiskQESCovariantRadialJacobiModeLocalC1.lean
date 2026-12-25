import AdS4CFT3.DiskQESCovariantRadialJacobiModeContinuousInverse
import AdS4CFT3.DiskQESCovariantRadialJacobiModeLocalFluxSystem
import AdS4CFT3.DiskQESLocalScalarPrimitiveFTC

/-! # Genuine C¹ interior height modes for arbitrary measured state sources

The two actual weak reconstructed normal height Fourier
moments and their two true radial flux moments satisfy
local scalar weak derivative equations. The scalar weak
primitive theorem produces continuous absolutely continuous
representatives. The strict negative radial kinetic
determinant gives the exact continuous inverse slope
representatives. The actual FTC then upgrades both
height modes to genuine pointwise C¹ interior profiles.

This is modewise regularity in the physical radial
coordinate for arbitrary measured L² state sources.
The fluxes remain absolutely continuous; no C² claim
for arbitrary L² forcing or summability of all angular
jets is made.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem continuous_scalar_primitive_on_strip {r s:ℝ} (RS:r<s) {g:ℝ→ℝ}
    (I:IntervalIntegrable g volume r s) (c:ℝ):
    ContinuousOn (fun t=>c+∫x in r..t,g x) (Icc r s):=by
  have C:ContinuousOn (fun t=>∫x in r..t,g x) (uIcc r s):=
    (I.absolutelyContinuousOnInterval_intervalIntegral (c:=r) left_mem_uIcc).continuousOn
  rw [uIcc_of_le RS.le] at C
  exact continuousOn_const.add C

structure LocalActualNormalJacobiMode {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S)
    (q:ℕ) (β r s:ℝ) where
  spaceHeight : ℝ→ℝ
  timeHeight : ℝ→ℝ
  spaceFlux : ℝ→ℝ
  timeFlux : ℝ→ℝ
  spaceHeightContinuous : ContinuousOn spaceHeight (Icc r s)
  timeHeightContinuous : ContinuousOn timeHeight (Icc r s)
  spaceFluxContinuous : ContinuousOn spaceFlux (Icc r s)
  timeFluxContinuous : ContinuousOn timeFlux (Icc r s)
  spaceHeightAE : ∀ᵐt ∂volume.restrict (Ioo r s),spaceHeight t=S.jacobiHeightMoment u 0 q β t
  timeHeightAE : ∀ᵐt ∂volume.restrict (Ioo r s),timeHeight t=S.jacobiHeightMoment u 1 q β t
  spaceFluxAE : ∀ᵐt ∂volume.restrict (Ioo r s),spaceFlux t=S.jacobiSpatialModeFlux u q β t
  timeFluxAE : ∀ᵐt ∂volume.restrict (Ioo r s),timeFlux t=S.jacobiTemporalModeFlux u q β t
  spaceSlope : ℝ→ℝ
  timeSlope : ℝ→ℝ
  spaceSlopeContinuous : ContinuousOn spaceSlope (Icc r s)
  timeSlopeContinuous : ContinuousOn timeSlope (Icc r s)
  spaceSlopeAE : ∀ᵐt ∂volume.restrict (Ioo r s),spaceSlope t=S.jacobiHeightRadialMoment u 0 q β t
  timeSlopeAE : ∀ᵐt ∂volume.restrict (Ioo r s),timeSlope t=S.jacobiHeightRadialMoment u 1 q β t
  spaceDerivative : ∀t∈Ioo r s,HasDerivAt spaceHeight (spaceSlope t) t
  timeDerivative : ∀t∈Ioo r s,HasDerivAt timeHeight (timeSlope t) t
  spaceInverseExact : ∀t,spaceSlope t=S.radialHeightSlopeInverse 0 t (spaceHeight t) (spaceFlux t) (timeFlux t)
  timeInverseExact : ∀t,timeSlope t=S.radialHeightSlopeInverse 1 t (spaceHeight t) (spaceFlux t) (timeFlux t)

theorem SmallActualCovariantRadialSolution.local_actual_normal_jacobi_mode {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀v,S.physicalJacobiPair u v+S.stateJacobiWork F J v=0)
    (q:ℕ) (β:ℝ) {r s:ℝ} (R:0<r) (RS:r<s) (T:s<1):
    Nonempty (LocalActualNormalJacobiMode S u q β r s) := by
  have WH:=S.jacobi_height_moment_local_weak_derivative u 0 q β R RS T
  have WT:=S.jacobi_height_moment_local_weak_derivative u 1 q β R RS T
  have WP:=S.jacobi_spatial_mode_local_weak_flux u F J E q β R RS T
  have WQ:=S.jacobi_temporal_mode_local_weak_flux u F J E q β R RS T
  obtain ⟨ch,HA⟩:=scalar_weak_primitive_absolutelyContinuousOn RS WH
  obtain ⟨ct,TA⟩:=scalar_weak_primitive_absolutelyContinuousOn RS WT
  obtain ⟨cp,PA⟩:=scalar_weak_primitive_absolutelyContinuousOn RS WP
  obtain ⟨cq,QA⟩:=scalar_weak_primitive_absolutelyContinuousOn RS WQ
  let H:=fun t=>ch+∫x in r..t,S.jacobiHeightRadialMoment u 0 q β x
  let U:=fun t=>ct+∫x in r..t,S.jacobiHeightRadialMoment u 1 q β x
  let P:=fun t=>cp+∫x in r..t,S.jacobiSpatialModeForce u q β x+weakPointwiseCosMoment F q β x
  let Q:=fun t=>cq+∫x in r..t,S.jacobiTemporalModeForce u q β x+weakPointwiseCosMoment J q β x
  have HC:ContinuousOn H (Icc r s):=continuous_scalar_primitive_on_strip RS WH.2.1 ch
  have UC:ContinuousOn U (Icc r s):=continuous_scalar_primitive_on_strip RS WT.2.1 ct
  have PC:ContinuousOn P (Icc r s):=continuous_scalar_primitive_on_strip RS WP.2.1 cp
  have QC:ContinuousOn Q (Icc r s):=continuous_scalar_primitive_on_strip RS WQ.2.1 cq
  let g:=fun t=>S.radialHeightSlopeInverse 0 t (H t) (P t) (Q t)
  let k:=fun t=>S.radialHeightSlopeInverse 1 t (H t) (P t) (Q t)
  have GC:ContinuousOn g (Icc r s):=S.radial_height_slope_inverse_continuous_on 0 R T HC PC QC
  have KC:ContinuousOn k (Icc r s):=S.radial_height_slope_inverse_continuous_on 1 R T HC PC QC
  have M (i:Fin 2):∀ᵐt ∂volume.restrict (Ioo r s),
      S.jacobiHeightRadialMoment u i q β t=S.radialHeightSlopeInverse i t (H t) (P t) (Q t):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo,HA,PA,QA] with t X A B C
    have T0:t∈Ioo (0:ℝ) 1:=⟨R.trans X.1,X.2.trans T⟩
    change S.jacobiHeightMoment u 0 q β t=H t at A
    change S.jacobiSpatialModeFlux u q β t=P t at B
    change S.jacobiTemporalModeFlux u q β t=Q t at C
    rw [S.actual_mode_radial_height_slope_inverse u q β T0 i,A,B,C]
  have GS:∀ᵐt ∂volume.restrict (Ioo r s),S.jacobiHeightRadialMoment u 0 q β t=g t:=M 0
  have KS:∀ᵐt ∂volume.restrict (Ioo r s),S.jacobiHeightRadialMoment u 1 q β t=k t:=M 1
  refine ⟨⟨H,U,P,Q,HC,UC,PC,QC,(HA.mono fun _ h=>h.symm),(TA.mono fun _ h=>h.symm),(PA.mono fun _ h=>h.symm),(QA.mono fun _ h=>h.symm),g,k,GC,KC,(GS.mono fun _ h=>h.symm),(KS.mono fun _ h=>h.symm),?_,?_,?_,?_⟩⟩
  · intro t X
    exact scalar_actual_primitive_derivative_ae_continuous RS GC GS X
  · intro t X
    exact scalar_actual_primitive_derivative_ae_continuous RS KC KS X
  · intro t;rfl
  · intro t;rfl

theorem SmallActualCovariantRadialSolution.local_actual_state_response_normal_mode {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F J:DiskGradientL2)
    (q:ℕ) (β:ℝ) {r s:ℝ} (R:0<r) (RS:r<s) (T:s<1):
    Nonempty (LocalActualNormalJacobiMode S (S.stateJacobiResponse F J) q β r s):=by
  apply S.local_actual_normal_jacobi_mode (S.stateJacobiResponse F J) F J _ q β R RS T
  intro v
  rw [S.state_jacobi_physical_work,neg_add_cancel]

#print axioms SmallActualCovariantRadialSolution.local_actual_state_response_normal_mode
end AdS4CFT3.DiskQES.Covariant
