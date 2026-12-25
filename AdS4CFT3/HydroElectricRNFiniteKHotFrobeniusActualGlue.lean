import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusExteriorGerm
import AdS4CFT3.HydroElectricRNComplexOneSidedGlue
/-!
# Genuine C² RN radial solution from local analytic horizon and exterior trajectory
The finite exterior starts with precisely the local analytic
field and derivative. At the matching radius its right
second derivative tends the original local second derivative
by the true regular nonsingular equation. The actual C¹
gluing lemma for both field and slope therefore supplies
the physical equation at the join as well. The complete
solution is regular on [0,1], not two unconnected pieces.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

def horizonAccel (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (x:ℝ):ℂ:=
  ((horizonPotential a K c x:ℂ)*Y x-((horizonPolySlope a x:ℂ)+2*s)*D x)/(horizonPoly a x:ℂ)

lemma horizonAccel_cont_at (a K c:ℝ) (s:ℂ) {Y D:ℝ→ℂ} {r:ℝ}
    (YC:ContinuousAt Y r) (DC:ContinuousAt D r) (NZ:horizonPoly a r≠0):
    ContinuousAt (horizonAccel a K c s Y D) r:=by
  unfold horizonAccel horizonPotential horizonPolySlope horizonPoly
  fun_prop (disch:=first | exact ofReal_ne_zero.mpr NZ | positivity)

lemma horizonAccel_from_eq {a K c x:ℝ} {s Y D Z:ℂ}
    (F:horizonPoly a x≠0)
    (E:(horizonPoly a x:ℂ)*Z+((horizonPolySlope a x:ℂ)+2*s)*D-
      (horizonPotential a K c x:ℂ)*Y=0):
    Z=((horizonPotential a K c x:ℂ)*Y-((horizonPolySlope a x:ℂ)+2*s)*D)/(horizonPoly a x:ℂ):=by
  apply (eq_div_iff (ofReal_ne_zero.mpr F)).mpr
  linear_combination (norm:=ring) E

lemma actual_exterior_first_second {a K c r:ℝ} (ha:0≤a) (hot:a<3) (R:0<r)
    {s H:ℂ} {Y D:ℝ→ℂ} (A:RNExteriorOn a K c r s H Y D)
    {x:ℝ} (X:x∈Ioo r (1:ℝ)):
    HasDerivAt Y (D x) x∧HasDerivAt D (horizonAccel a K c s Y D x) x:=by
  obtain ⟨Z,YD,DD,E⟩:=A.equation x X
  have F:horizonPoly a x≠0:=
    (horizon_poly_exterior_positive ha hot R ⟨x,Ioo_subset_Icc_self X⟩).ne'
  exact ⟨YD,DD.congr_deriv (horizonAccel_from_eq F E)⟩

lemma actual_local_accel_match {a K c r:ℝ} (ha:0≤a) (hot:a<3)
    (R0:0<r) (R1:r<1) (R:r<frobRadius a K c)
    {s H:ℂ} (S:s∈frobDisk a) {Y D:ℝ→ℂ} (A:RNExteriorOn a K c r s H Y D):
    horizonSecondReal a K c s H r=horizonAccel a K c s Y D r:=by
  have Z:‖(r:ℂ)‖≤frobRadius a K c:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos R0];exact R.le
  have E:=frob_actual_complex_ODE (H:=H) hot S Z
  have F:horizonPoly a r≠0:=
    (horizon_poly_exterior_positive ha hot R0 ⟨r,⟨le_rfl,R1.le⟩⟩).ne'
  have O:(horizonPoly a r:ℂ)*horizonSecondReal a K c s H r+
      ((horizonPolySlope a r:ℂ)+2*s)*horizonSlopeReal a K c s H r-
      (horizonPotential a K c r:ℂ)*horizonFieldReal a K c s H r=0:=by
    unfold horizonPoly horizonPolySlope horizonPotential horizonSecondReal horizonSlopeReal horizonFieldReal
    push_cast
    exact E
  rw [←A.initialY,←A.initialD] at O
  exact horizonAccel_from_eq F O

def gluedHorizonField (a K c r:ℝ) (s H:ℂ) (Y:ℝ→ℂ):ℝ→ℂ:=
  joinRadial r (horizonFieldReal a K c s H) Y
def gluedHorizonSlope (a K c r:ℝ) (s H:ℂ) (D:ℝ→ℂ):ℝ→ℂ:=
  joinRadial r (horizonSlopeReal a K c s H) D

theorem actual_glued_horizon {a K c r:ℝ} (ha:0≤a) (hot:a<3)
    (R0:0<r) (R1:r<1) (R:r<frobRadius a K c)
    {s H:ℂ} (S:s∈frobDisk a) {Y D:ℝ→ℂ} (A:RNExteriorOn a K c r s H Y D):
    HorizonRegularOn a K c s 1 (gluedHorizonField a K c r s H Y) (gluedHorizonSlope a K c r s H D)∧
    gluedHorizonField a K c r s H Y 0=H :=by
  let L:=horizonFieldReal a K c s H
  let M:=horizonSlopeReal a K c s H
  let N:=horizonSecondReal a K c s H
  obtain ⟨B,H0,_⟩:=actual_local_horizon_frobenius (H:=H) hot S R0 R
  have C1:ContinuousOn (joinRadial r L Y) (Icc 0 1):=
    joinRadial_continuousOn B.fieldC A.fieldC.continuousOn A.initialY.symm
  have C2:ContinuousOn (joinRadial r M D) (Icc 0 1):=
    joinRadial_continuousOn B.slopeC A.slopeC.continuousOn A.initialD.symm
  have F:horizonPoly a r≠0:=
    (horizon_poly_exterior_positive ha hot R0 ⟨r,⟨le_rfl,R1.le⟩⟩).ne'
  have LD:=horizon_field_real_derivatives (H:=H) hot S R ⟨R0.le,le_rfl⟩
  have JD:HasDerivAt (joinRadial r L Y) (M r) r:=
    joinRadial_deriv_at_match R1 LD.1 A.fieldC.continuousAt A.slopeC.continuousAt
      A.initialY.symm A.initialD (fun x X=>(actual_exterior_first_second ha hot R0 A X).1)
  have JR:HasDerivAt (joinRadial r M D) (N r) r:=
    joinRadial_deriv_at_match R1 LD.2 A.slopeC.continuousAt
      (horizonAccel_cont_at a K c s A.fieldC.continuousAt A.slopeC.continuousAt F)
      A.initialD.symm (actual_local_accel_match ha hot R0 R1 R S A).symm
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
        rw [←A.initialD,←A.initialY,actual_local_accel_match ha hot R0 R1 R S A]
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

theorem actual_reflected_glued_RN {a K c r:ℝ} (ha:0≤a) (hot:a<3)
    (R0:0<r) (R1:r<1) (R:r<frobRadius a K c)
    {s H:ℂ} (S:s∈frobDisk a) {Y D:ℝ→ℂ} (A:RNExteriorOn a K c r s H Y D):
    let W:=reverseField (gluedHorizonField a K c r s H Y)
    let T:=reverseSlope (gluedHorizonSlope a K c r s H D)
    RegularEF a K c s W T∧W 1=H∧W 0=Y 1∧T 0= -D 1:=by
  obtain ⟨B,H0⟩:=actual_glued_horizon ha hot R0 R1 R S A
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
