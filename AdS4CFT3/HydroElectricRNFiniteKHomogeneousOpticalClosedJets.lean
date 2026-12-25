import AdS4CFT3.HydroElectricRNFiniteKHotDyonicFullClosed
import AdS4CFT3.HydroElectricRNFiniteKExtremalHomogeneousVector
/-!
# Common true homogeneous optical vector jet at hot and extremal horizons

For the actual k=0 scalar optical master, use the separate
proved simple- and double-zero horizon derivative theorems.
The metric B=B₀+4∫u²L is the true integral of the physical
Einstein constraint. All its radial derivatives are genuine
and extend continuously through the tip; the common one-form
L is already scaled by μ. This is not a finite-k gauge limit.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open Polar Polar.ComponentCompat Polar.ComponentCompat.Homogeneous ExtremalAxial HotAxial DyonicBulk

def homogeneousOpticalAccel (a:ℝ) (s:ℂ) (L LD:ℝ→ℂ) (u:ℝ):ℂ:=
  if a=3 then axialOriginalSecond 0 0 s L LD u else axialHotSecond a 0 0 s L LD u
lemma homogeneous_optical_accel_regular {a:ℝ} {s:ℂ} {L LD:ℝ→ℂ} (ha:0≤a) (h3:a≤3)
    (S:0≤s.re) (s0:s≠0) (A:RegularEF a 0 0 s L LD):
    ContinuousOn (homogeneousOpticalAccel a s L LD) (Icc 0 1)∧
    (∀u∈Ioo (0:ℝ) 1,HasDerivAt LD (homogeneousOpticalAccel a s L LD u) u):=by
  rcases h3.lt_or_eq with h|h
  · have C:=actual_axial_hot_third_regular ha h S A
    rw [show homogeneousOpticalAccel a s L LD=axialHotSecond a 0 0 s L LD by funext u;simp [homogeneousOpticalAccel,h.ne]]
    exact ⟨C.secondC,C.secondD⟩
  · subst a
    have C:=axial_extremal_third_regular S s0 A
    rw [show homogeneousOpticalAccel 3 s L LD=axialOriginalSecond 0 0 s L LD by funext u;simp [homogeneousOpticalAccel]]
    exact ⟨C.secondC,C.secondD⟩
lemma homogeneous_optical_equation {a:ℝ} {s:ℂ} {L LD:ℝ→ℂ} (ha:0≤a) (h3:a≤3)
    (S:0≤s.re) (s0:s≠0) (A:RegularEF a 0 0 s L LD) {u:ℝ} (U:u∈Ioo 0 1):
    (f a u:ℂ)*homogeneousOpticalAccel a s L LD u+((fp a u:ℂ)-2*s)*LD u-4*(a:ℂ)*(u:ℂ)^2*L u=0:=by
  obtain ⟨Z,_,ZD,E⟩:=A.equation u U
  have h:=ZD.unique ((homogeneous_optical_accel_regular ha h3 S s0 A).2 u U)
  rw [h] at E
  unfold V at E
  push_cast at E
  simpa using E

def homogeneousV (L:ℝ→ℂ) (B0:ℂ) (u:ℝ):AxialEFComponents:=⟨vectorB L B0 u,0,L u⟩
def homogeneousVD (L LD:ℝ→ℂ) (u:ℝ):AxialEFComponents:=⟨vectorBd L u,0,LD u⟩
def homogeneousVDD (a:ℝ) (s:ℂ) (L LD:ℝ→ℂ) (u:ℝ):AxialEFComponents:=
  ⟨vectorBdd L LD u,0,homogeneousOpticalAccel a s L LD u⟩

theorem actual_homogeneous_optical_closed_jet {a:ℝ} {s:ℂ} {L LD:ℝ→ℂ} (ha:0≤a) (h3:a≤3)
    (S:0≤s.re) (s0:s≠0) (A:RegularEF a 0 0 s L LD) (B0:ℂ):
    ClosedAxialJets (homogeneousV L B0) (homogeneousVD L LD) (homogeneousVDD a s L LD):=by
  obtain ⟨C,LD2⟩:=homogeneous_optical_accel_regular ha h3 S s0 A
  have X:ContinuousOn (fun u:ℝ=>(u:ℂ)) (Icc 0 1):=Complex.continuous_ofReal.continuousOn
  have B:=vectorB_continuous B0 A.fieldC
  have D:ContinuousOn (vectorBd L) (Icc 0 1):=((X.pow 2).const_mul 4).mul A.fieldC
  have E:ContinuousOn (vectorBdd L LD) (Icc 0 1):=
    ((X.const_mul 8).mul A.fieldC).add (((X.pow 2).const_mul 4).mul A.slopeC)
  have P:∀u∈Ioo (0:ℝ) 1,HasDerivAt L (LD u) u:=by intro u U;obtain ⟨_,H,_,_⟩:=A.equation u U;exact H
  constructor
  intro i
  fin_cases i
  · exact ⟨B.mono Ioc_subset_Icc_self,D.mono Ioc_subset_Icc_self,E.mono Ioc_subset_Icc_self,
      fun u U=>vectorB_deriv B0 A.fieldC U (P u U),fun u U=>vectorBd_deriv (P u U)⟩
  · exact ⟨continuousOn_const,continuousOn_const,continuousOn_const,fun u U=>hasDerivAt_const u 0,
      fun u U=>hasDerivAt_const u 0⟩
  · exact ⟨A.fieldC.mono Ioc_subset_Icc_self,A.slopeC.mono Ioc_subset_Icc_self,C.mono Ioc_subset_Icc_self,P,LD2⟩

/-- All direct y-vector Einstein rows from the same integral B and
    its actual second derivative, independent of a and frequency. -/
theorem homogeneous_optical_odd_Einstein {a:ℝ} (ha:0<a) (s B0:ℂ) (L LD:ℝ→ℂ) {u:ℝ} (U:u∈Ioo 0 1):
    ∀i j:Fin 4,axialOddEinstein (homogeneousBackground a u) s 0 (homogeneousV L B0 u)
      (homogeneousVD L LD u) (homogeneousVDD a s L LD u) i j=0:=by
  let b:=homogeneousBackground a u
  let e:=homogeneousV L B0 u
  let d:=homogeneousVD L LD u
  let dd:=homogeneousVDD a s L LD u
  have a0:b.a≠0:=ofReal_ne_zero.mpr ha.ne'
  have x0:b.x≠0:=ofReal_ne_zero.mpr U.1.ne'
  have BG:=hot_axial_background_coef (B:=b) U.1.ne' rfl rfl rfl (homogeneous_background_fp a u)
  have Y:axialEinsteinUY b s 0 e d dd=0:=by
    rw [axial_einstein_uy_constraint b s 0 e d dd BG]
    dsimp [b,e,d,dd,homogeneousBackground,homogeneousV,homogeneousVD,homogeneousVDD,vectorBd,vectorBdd]
    field_simp [ofReal_ne_zero.mpr U.1.ne']
    ring
  have Z:axialEinsteinVY b s 0 e d dd=0:=by
    have W:=axial_einstein_vy_constraint b s 0 e d dd BG
    rw [Y,mul_zero,sub_zero] at W
    rw [W]
    dsimp [b,e,d,homogeneousBackground,homogeneousV,homogeneousVD,vectorBd]
    ring
  have V:axialEinsteinZY b s 0 e d=0:=by unfold axialEinsteinZY;ring
  exact axial_odd_all_einstein_zero b s 0 e d dd a0 x0
    ((axial_einstein_vy_direct b s 0 e d dd a0 x0).trans Z)
    ((axial_einstein_uy_direct b s 0 e d dd a0 x0).trans Y)
    ((axial_einstein_zy_direct b s 0 e d dd a0 x0).trans V)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
