import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhysicalThirdCore
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusCommonFamily
/-!
# Third true physical radial jet of the common continued family
The actual common glued solution has its local analytic
horizon branch on the fixed inner radial interval. Applying
the global higher-jet lemma and reversing x=1−u provides
actual continuous second and third derivatives of the
original physical master for every nearby complex frequency,
including genuine damped modes.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotAxial Polar Polar.ComponentCompat AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer

lemma shear_joint_light_slope_local {a:ℝ} (ha:0≤a) (hot:a<3) (p:FrobParameter):
    EqOn (lightSlopeOf (shearJointD a ha hot p))
      (horizonSlopeReal a p.1 p.2.1 p.2.2 1) (Icc 0 (shearMatch a)):=by
  intro x X
  unfold lightSlopeOf shearJointD reverseSlope gluedHorizonSlope
  rw [show 1-(1-x)=x by ring,joinRadial_eq_left X.2,neg_neg]

def shearJointSecond (a:ℝ) (ha:0≤a) (hot:a<3) (p:FrobParameter) (u:ℝ):ℂ:=
  continuedLightSecond a p.1 p.2.1 p.2.2 1
    (lightFieldOf (shearJointY a ha hot p)) (lightSlopeOf (shearJointD a ha hot p)) (1-u)

def shearJointThird (a:ℝ) (ha:0≤a) (hot:a<3) (p:FrobParameter) (u:ℝ):ℂ:=
  -continuedLightThird a p.1 p.2.1 p.2.2 1
    (lightFieldOf (shearJointY a ha hot p)) (lightSlopeOf (shearJointD a ha hot p))
    (continuedLightSecond a p.1 p.2.1 p.2.2 1
      (lightFieldOf (shearJointY a ha hot p)) (lightSlopeOf (shearJointD a ha hot p))) (1-u)

theorem actual_shear_joint_third_regular {a:ℝ} (ha:0≤a) (hot:a<3) {p:FrobParameter}
    (P:p∈shearJointDomain a ha hot):
    HotAxialThirdRegular a p.1 p.2.1 p.2.2
      (shearJointY a ha hot p) (shearJointD a ha hot p)
      (shearJointSecond a ha hot p) (shearJointThird a ha hot p):=by
  have B:RegularEF a p.1 p.2.1 p.2.2 (shearJointY a ha hot p) (shearJointD a ha hot p):=
    (actual_shear_joint_regular ha hot P).1
  obtain ⟨ZC,WC,QD,WD⟩:=actual_continued_light_third ha hot P.1.1
    (shear_match_pos hot) (shear_match_lt_one hot) (shear_match_lt_radius hot P.1) B
    (shear_joint_light_slope_local ha hot p)
  have rd:ContinuousOn (fun x:ℝ=>1-x) (Icc 0 1):=(continuous_const.sub continuous_id).continuousOn
  refine ⟨B,ZC.comp rd reverse_maps,(WC.comp rd reverse_maps).neg,?_,?_⟩
  · intro u U
    have V:=((QD (1-u) (reverse_chart_open U)).scomp u (reverseD u)).neg
    apply (V.congr_of_eventuallyEq ?_).congr_deriv
    · simp [shearJointSecond,Complex.real_smul]
    · filter_upwards [] with v
      simp [lightSlopeOf]
  · intro u U
    apply ((WD (1-u) (reverse_chart_open U)).scomp u (reverseD u)).congr_deriv
    simp [shearJointThird,Complex.real_smul]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
