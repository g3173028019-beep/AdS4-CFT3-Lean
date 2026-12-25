import AdS4CFT3.ThermalHairPolarDynamicFamilyJointAngularPhysicalEnds

/-! # Fixed true harmonic coordinates are the zero-angle joint chart plus λd

The geometric family varies only the zero-angle physical
areal coefficients; changing the compact harmonic adds
λd to the Schur coordinate L. Thus actual joint UV/tip
limits and joint annular continuity at all fixed positive
harmonics follow from the same physical background
coordinates, with no additional independent assumptions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Filter Set
open scoped Topology

def addHarmonicCoordinate (lam:ℝ) (x:Coordinates):Coordinates:=
  ![x 0,x 1,x 2+lam*x 0,x 3,x 4,x 5,x 6]

def baldFixedAngularTip (lam:ℝ):Coordinates:=![1,0,lam+2,0,0,1,-(9/4)]

theorem add_harmonic_coordinate_continuous (lam:ℝ):Continuous (addHarmonicCoordinate lam):=by
  apply continuous_pi
  intro i;fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · have A:Continuous (fun x:Coordinates=>x 0):=continuous_apply (0:Fin 7)
    have B:Continuous (fun x:Coordinates=>x 2):=continuous_apply (2:Fin 7)
    exact B.add (A.const_mul lam)
  · exact continuous_apply 3
  · exact continuous_apply 4
  · exact continuous_apply 5
  · exact continuous_apply 6

theorem add_harmonic_coordinate_UV (lam:ℝ):addHarmonicCoordinate lam (uvOrigin 0)=uvOrigin lam:=by
  funext i;fin_cases i <;> norm_num [addHarmonicCoordinate,uvOrigin] <;> ring

theorem add_harmonic_coordinate_tip (lam:ℝ):
    addHarmonicCoordinate lam (baldFixedAngularTip 0)=baldFixedAngularTip lam:=by
  funext i;fin_cases i <;> norm_num [addHarmonicCoordinate,baldFixedAngularTip] <;> ring

def movingFixedHarmonicCoordinates {X:Type*} (P:X→PhysicalWeylProblem) (lam:ℝ) (w:X×ℝ):Coordinates:=
  let A:=P w.1
  physicalCoordinates A.d A.s A.Z A.p A.b A.M A.g lam (movingPhysicalRadius P w)

theorem moving_fixed_harmonic_coordinate_readout {X:Type*} (P:X→PhysicalWeylProblem) (lam:ℝ) (w:X×ℝ):
    movingFixedHarmonicCoordinates P lam w=addHarmonicCoordinate lam (movingZeroAngleCoordinates P w):=by
  funext i
  fin_cases i <;> dsimp [movingFixedHarmonicCoordinates,addHarmonicCoordinate,movingZeroAngleCoordinates,
    physicalCoordinates,physicalPath,toCoordinates,physicalData,ellR] <;> ring

theorem moving_fixed_harmonic_data_readout {X:Type*} (P:X→PhysicalWeylProblem) (lam:ℝ) (w:X×ℝ):
    fromCoordinates (P w.1).g lam (movingFixedHarmonicCoordinates P lam w)=physicalPath (P w.1).d (P w.1).s (P w.1).Z (P w.1).p (P w.1).b (P w.1).M (P w.1).g lam (movingPhysicalRadius P w):=by
  exact physical_normalized_data _ _ _ _ _ _ _ _ _

theorem moving_fixed_harmonic_joint_UV {X:Type*} [TopologicalSpace X] {P:X→PhysicalWeylProblem} {b:X}
    (H:Tendsto (movingZeroAngleCoordinates P) (𝓝 b ×ˢ atTop) (𝓝 (uvOrigin 0))) (lam:ℝ):
    Tendsto (movingFixedHarmonicCoordinates P lam) (𝓝 b ×ˢ atTop) (𝓝 (uvOrigin lam)):=by
  have T: Tendsto (addHarmonicCoordinate lam ∘ movingZeroAngleCoordinates P) (𝓝 b ×ˢ atTop)
    (𝓝 (addHarmonicCoordinate lam (uvOrigin 0))):=(add_harmonic_coordinate_continuous lam).continuousAt.tendsto.comp H
  rw [add_harmonic_coordinate_UV] at T
  apply T.congr'
  exact Eventually.of_forall fun w=>(moving_fixed_harmonic_coordinate_readout P lam w).symm

theorem moving_fixed_harmonic_joint_tip {X:Type*} [TopologicalSpace X] {P:X→PhysicalWeylProblem} {b:X}
    (H:Tendsto (movingZeroAngleCoordinates P) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 (baldFixedAngularTip 0))) (lam:ℝ):
    Tendsto (movingFixedHarmonicCoordinates P lam) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 (baldFixedAngularTip lam)):=by
  have T:Tendsto (addHarmonicCoordinate lam ∘ movingZeroAngleCoordinates P) (𝓝 b ×ˢ 𝓝[>](0:ℝ))
    (𝓝 (addHarmonicCoordinate lam (baldFixedAngularTip 0))):=(add_harmonic_coordinate_continuous lam).continuousAt.tendsto.comp H
  rw [add_harmonic_coordinate_tip] at T
  apply T.congr'
  exact Eventually.of_forall fun w=>(moving_fixed_harmonic_coordinate_readout P lam w).symm

theorem moving_fixed_harmonic_joint_interior {X:Type*} [TopologicalSpace X] {P:X→PhysicalWeylProblem} {b:X}
    (H:∀t>0,ContinuousAt (movingZeroAngleCoordinates P) (b,t)) (lam:ℝ):
    ∀t>0,ContinuousAt (movingFixedHarmonicCoordinates P lam) (b,t):=by
  intro t ht
  have C:ContinuousAt (addHarmonicCoordinate lam ∘ movingZeroAngleCoordinates P) (b,t):=
    (add_harmonic_coordinate_continuous lam).continuousAt.comp (H t ht)
  have e:movingFixedHarmonicCoordinates P lam=addHarmonicCoordinate lam ∘ movingZeroAngleCoordinates P:=by
    funext w;exact moving_fixed_harmonic_coordinate_readout P lam w
  rwa [e]

#print axioms moving_fixed_harmonic_joint_UV
#print axioms moving_fixed_harmonic_joint_tip
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular

