import AdS4CFT3.DiskQESCovariantRadialJacobiGlobalPositiveAxis
import AdS4CFT3.DiskQESCovariantRadialJacobiModeLocalFluxSystem

/-! # Actual global coupled mode flux law

The two global C¹ height representatives reconstruct the
same actual physical radial fluxes by the exact kinetic
matrix and spatial-height coupling. Their continuous
representatives agree with the measured local AC primitives
on every compact strip. The literal integrated radial
normal flux balance therefore holds on every interior
interval, even with arbitrary measured L² state source.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem continuous_measured_local_flux_integral {v f g:ℝ→ℝ}
    (VC:ContinuousOn v (Ioo (0:ℝ) 1)) (V:v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] f)
    (W:∀a b,0<a→a<b→b<1→ScalarWeakDerivativeOn a b f g)
    {r s:ℝ} (R:0<r) (RS:r≤s) (T:s<1):
    v s-v r=∫t in r..s,g t:=by
  let a:=r/2
  let b:=(s+1)/2
  have A:0<a:=by dsimp [a];linarith only [R]
  have B:b<1:=by dsimp [b];linarith only [T]
  have AR:a<r:=by dsimp [a];linarith only [R]
  have SB:s<b:=by dsimp [b];linarith only [T]
  have AB:a<b:=AR.trans_le (RS.trans SB.le)
  have L:=W a b A AB B
  obtain ⟨c,C⟩:=scalar_weak_primitive_absolutelyContinuousOn AB L
  let p:=fun t=>c+∫x in a..t,g x
  have P:ContinuousOn p (Icc a b):=continuous_scalar_primitive_on_strip AB L.2.1 c
  have Z:Ioo a b⊆Ioo (0:ℝ) 1:=fun t X=>⟨A.trans X.1,X.2.trans B⟩
  have V0:v=ᵐ[volume.restrict (Ioo a b)] f:=ae_mono (Measure.restrict_mono Z le_rfl) V
  have C0:f=ᵐ[volume.restrict (Ioo a b)] p:=C
  have E:v=ᵐ[volume.restrict (Ioo a b)] p:=V0.trans C0
  have J:=Measure.eqOn_open_of_ae_eq E isOpen_Ioo (VC.mono Z) (P.mono Ioo_subset_Icc_self)
  have R0:r∈Ioo a b:=⟨AR,RS.trans_lt SB⟩
  have S0:s∈Ioo a b:=⟨AR.trans_le RS,SB⟩
  rw [J R0,J S0]
  change c+(∫x in a..s,g x)-(c+∫x in a..r,g x)=_
  have I:(∫x in a..r,g x)+(∫x in r..s,g x)=∫x in a..s,g x:=
    intervalIntegral.integral_add_adjacent_intervals
      (L.2.1.mono_set (by rw [uIcc_of_le AR.le,uIcc_of_le AB.le];exact Icc_subset_Icc_right R0.2.le))
      (L.2.1.mono_set (by rw [uIcc_of_le RS,uIcc_of_le AB.le];exact Icc_subset_Icc AR.le SB.le))
  rw [←I]
  ring

def SmallActualCovariantRadialSolution.classicalModeSpatialFlux {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (v w:ℝ→ℝ) (t:ℝ):ℝ :=
  S.radialKineticHeightEntry 1 t*v t+S.radialKineticEntry 1 1 t*deriv v t+
    S.radialKineticEntry 1 3 t*deriv w t

def SmallActualCovariantRadialSolution.classicalModeTemporalFlux {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (v w:ℝ→ℝ) (t:ℝ):ℝ :=
  S.radialKineticHeightEntry 3 t*v t+S.radialKineticEntry 1 3 t*deriv v t+
    S.radialKineticEntry 3 3 t*deriv w t

theorem SmallActualCovariantRadialSolution.classical_mode_flux_ae {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β:ℝ) {v w:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) w):
    S.classicalModeSpatialFlux v w=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] S.jacobiSpatialModeFlux u q β ∧
    S.classicalModeTemporalFlux v w=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] S.jacobiTemporalModeFlux u q β := by
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo,V.measured,V.derivative,W.derivative] with t T H D D'
    obtain ⟨E,_⟩:=S.jacobi_mode_radial_kinetic_equations u q β T
    unfold SmallActualCovariantRadialSolution.classicalModeSpatialFlux
    rw [H,D,D',E]
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo,V.measured,V.derivative,W.derivative] with t T H D D'
    obtain ⟨_,E⟩:=S.jacobi_mode_radial_kinetic_equations u q β T
    unfold SmallActualCovariantRadialSolution.classicalModeTemporalFlux
    rw [H,D,D',E]

theorem SmallActualCovariantRadialSolution.classical_mode_flux_continuous {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {v w:ℝ→ℝ}
    (V:∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ v t ∧ ContinuousAt (deriv v) t)
    (W:∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ w t ∧ ContinuousAt (deriv w) t):
    ContinuousOn (S.classicalModeSpatialFlux v w) (Ioo (0:ℝ) 1) ∧
    ContinuousOn (S.classicalModeTemporalFlux v w) (Ioo (0:ℝ) 1):=by
  have VC:ContinuousOn v (Ioo (0:ℝ) 1):=fun t T=>(V t T).1.continuousAt.continuousWithinAt
  have DC:ContinuousOn (deriv v) (Ioo (0:ℝ) 1):=fun t T=>(V t T).2.continuousWithinAt
  have TC:ContinuousOn (deriv w) (Ioo (0:ℝ) 1):=fun t T=>(W t T).2.continuousWithinAt
  have PC:ContinuousOn radialWeight (Ioo (0:ℝ) 1):=fun t T=>(jacobi_radial_weight_d T).continuousAt.continuousWithinAt
  have A (i j:Fin 5):ContinuousOn (S.radialKineticEntry i j) (Ioo (0:ℝ) 1):=
    PC.mul (S.mode_jacobi_coefficient_continuous i j).continuousOn
  have B (j:Fin 5):ContinuousOn (S.radialKineticHeightEntry j) (Ioo (0:ℝ) 1):=
    PC.sqrt.mul (S.mode_jacobi_coefficient_continuous 0 j).continuousOn
  exact ⟨(((B 1).mul VC).add ((A 1 1).mul DC)).add ((A 1 3).mul TC),
    (((B 3).mul VC).add ((A 1 3).mul DC)).add ((A 3 3).mul TC)⟩

theorem SmallActualCovariantRadialSolution.classical_mode_flux_integral {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀z,S.physicalJacobiPair u z+S.stateJacobiWork F J z=0) (q:ℕ) (β:ℝ) {v w:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) w)
    {r s:ℝ} (R:0<r) (RS:r≤s) (T:s<1):
    S.classicalModeSpatialFlux v w s-S.classicalModeSpatialFlux v w r=
      (∫t in r..s,S.jacobiSpatialModeForce u q β t+weakPointwiseCosMoment F q β t) ∧
    S.classicalModeTemporalFlux v w s-S.classicalModeTemporalFlux v w r=
      ∫t in r..s,S.jacobiTemporalModeForce u q β t+weakPointwiseCosMoment J q β t:=by
  obtain ⟨P,Q⟩:=S.classical_mode_flux_ae u q β V W
  obtain ⟨PC,QC⟩:=S.classical_mode_flux_continuous V.C1 W.C1
  exact ⟨continuous_measured_local_flux_integral PC P
    (fun _ _ A AB B=>S.jacobi_spatial_mode_local_weak_flux u F J E q β A AB B) R RS T,
    continuous_measured_local_flux_integral QC Q
    (fun _ _ A AB B=>S.jacobi_temporal_mode_local_weak_flux u F J E q β A AB B) R RS T⟩

#print axioms SmallActualCovariantRadialSolution.classical_mode_flux_integral
end AdS4CFT3.DiskQES.Covariant
