import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripLocal
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusActualGlue
/-!
# Complete radial solution with the enlarged physical frequency domain
At the finite match the local Frobenius second derivative is the
same nonsingular exterior acceleration. Hence true derivatives,
rather than merely field/slope traces, glue to the original EF
equation on the closed radial interval at unrestricted Fourier frequency.
-/
noncomputable section
set_option maxHeartbeats 190000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

lemma incoming_local_accel_match {a K c r:ℝ} (ha:0≤a) (hot:a<3)
    (R0:0<r) (R1:r<1) (R:r<frobRadius a K c)
    {s H:ℂ} (S:s∈incomingOpenHalfStrip a) {Y D:ℝ→ℂ} (A:RNExteriorOn a K c r s H Y D):
    horizonSecondReal a K c s H r=horizonAccel a K c s Y D r:=by
  have E:=incoming_real_equation (H:=H) hot S R (show r∈Icc 0 r from ⟨R0.le,le_rfl⟩)
  have F:horizonPoly a r≠0:=
    (horizon_poly_exterior_positive ha hot R0 ⟨r,⟨le_rfl,R1.le⟩⟩).ne'
  rw [←A.initialY,←A.initialD] at E
  exact horizonAccel_from_eq F E

theorem incoming_glued_horizon {a K c r:ℝ} (ha:0≤a) (hot:a<3)
    (R0:0<r) (R1:r<1) (R:r<frobRadius a K c)
    {s H:ℂ} (S:s∈incomingOpenHalfStrip a) {Y D:ℝ→ℂ} (A:RNExteriorOn a K c r s H Y D):
    HorizonRegularOn a K c s 1 (gluedHorizonField a K c r s H Y) (gluedHorizonSlope a K c r s H D)∧
    gluedHorizonField a K c r s H Y 0=H :=by
  let L:=horizonFieldReal a K c s H
  let M:=horizonSlopeReal a K c s H
  let N:=horizonSecondReal a K c s H
  obtain ⟨B,H0,_⟩:=incoming_local_horizon (H:=H) hot S R
  have C1:ContinuousOn (joinRadial r L Y) (Icc 0 1):=
    joinRadial_continuousOn B.fieldC A.fieldC.continuousOn A.initialY.symm
  have C2:ContinuousOn (joinRadial r M D) (Icc 0 1):=
    joinRadial_continuousOn B.slopeC A.slopeC.continuousOn A.initialD.symm
  have F:horizonPoly a r≠0:=
    (horizon_poly_exterior_positive ha hot R0 ⟨r,⟨le_rfl,R1.le⟩⟩).ne'
  have LD:=incoming_real_derivatives (H:=H) hot (incoming_open_mem S) R ⟨R0.le,le_rfl⟩
  have JD:HasDerivAt (joinRadial r L Y) (M r) r:=
    joinRadial_deriv_at_match R1 LD.1 A.fieldC.continuousAt A.slopeC.continuousAt
      A.initialY.symm A.initialD (fun x X=>(actual_exterior_first_second ha hot R0 A X).1)
  have JR:HasDerivAt (joinRadial r M D) (N r) r:=
    joinRadial_deriv_at_match R1 LD.2 A.slopeC.continuousAt
      (horizonAccel_cont_at a K c s A.fieldC.continuousAt A.slopeC.continuousAt F)
      A.initialD.symm (incoming_local_accel_match ha hot R0 R1 R S A).symm
      (fun x X=>(actual_exterior_first_second ha hot R0 A X).2)
  refine ⟨⟨C1,C2,?_⟩,?_⟩
  · intro x X
    rcases lt_trichotomy x r with Lx|Mx|Rx
    · obtain ⟨Z,P,Q,E⟩:=B.equation x ⟨X.1,Lx⟩
      refine ⟨Z,?_,joinRadial_deriv_at_left Lx Q,?_⟩
      · change HasDerivAt (joinRadial r L Y) (joinRadial r M D x) x
        rw [joinRadial_eq_left Lx.le]
        exact joinRadial_deriv_at_left Lx P
      · change (horizonPoly a x:ℂ)*Z+((horizonPolySlope a x:ℂ)+2*s)*joinRadial r M D x-
          (horizonPotential a K c x:ℂ)*joinRadial r L Y x=0
        rw [joinRadial_eq_left Lx.le,joinRadial_eq_left Lx.le]
        exact E
    · subst x
      refine ⟨N r,?_,JR,?_⟩
      · change HasDerivAt (joinRadial r L Y) (joinRadial r M D r) r
        rw [joinRadial_eq_left le_rfl]
        exact JD
      · change (horizonPoly a r:ℂ)*N r+((horizonPolySlope a r:ℂ)+2*s)*joinRadial r M D r-
          (horizonPotential a K c r:ℂ)*joinRadial r L Y r=0
        rw [joinRadial_eq_left le_rfl,joinRadial_eq_left le_rfl]
        unfold L M N
        rw [←A.initialD,←A.initialY,incoming_local_accel_match ha hot R0 R1 R S A]
        unfold horizonAccel
        field_simp [ofReal_ne_zero.mpr F] <;>ring
    · obtain ⟨Z,P,Q,E⟩:=A.equation x ⟨Rx,X.2⟩
      refine ⟨Z,?_,joinRadial_deriv_at_right Rx Q,?_⟩
      · change HasDerivAt (joinRadial r L Y) (joinRadial r M D x) x
        rw [joinRadial_eq_right Rx]
        exact joinRadial_deriv_at_right Rx P
      · change (horizonPoly a x:ℂ)*Z+((horizonPolySlope a x:ℂ)+2*s)*joinRadial r M D x-
          (horizonPotential a K c x:ℂ)*joinRadial r L Y x=0
        rw [joinRadial_eq_right Rx,joinRadial_eq_right Rx]
        exact E
  · unfold gluedHorizonField
    rw [joinRadial_eq_left R0.le]
    exact H0

theorem incoming_reflected_glued_RN {a K c r:ℝ} (ha:0≤a) (hot:a<3)
    (R0:0<r) (R1:r<1) (R:r<frobRadius a K c)
    {s H:ℂ} (S:s∈incomingOpenHalfStrip a) {Y D:ℝ→ℂ} (A:RNExteriorOn a K c r s H Y D):
    let W:=reverseField (gluedHorizonField a K c r s H Y)
    let T:=reverseSlope (gluedHorizonSlope a K c r s H D)
    RegularEF a K c s W T∧W 1=H∧W 0=Y 1∧T 0= -D 1:=by
  obtain ⟨B,H0⟩:=incoming_glued_horizon ha hot R0 R1 R S A
  let L:=gluedHorizonField a K c r s H Y
  let M:=gluedHorizonSlope a K c r s H D
  have Mp:MapsTo (fun u:ℝ=>1-u) (Icc 0 1) (Icc 0 1):=by
    intro u U;constructor <;>linarith [U.1,U.2]
  have C:Continuous (fun u:ℝ=>1-u):=continuous_const.sub continuous_id
  refine ⟨⟨B.fieldC.comp C.continuousOn Mp,(B.slopeC.comp C.continuousOn Mp).neg,?_⟩,?_,?_,?_⟩
  · intro u U
    exact reflected_horizon_original_equation B (by simpa only [sub_self] using U)
  · change L (1-1)=H
    simpa only [sub_self] using H0
  · change L (1-0)=Y 1
    rw [sub_zero]
    exact joinRadial_eq_right R1
  · change -M (1-0)= -D 1
    rw [sub_zero]
    exact congrArg Neg.neg (joinRadial_eq_right R1)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
