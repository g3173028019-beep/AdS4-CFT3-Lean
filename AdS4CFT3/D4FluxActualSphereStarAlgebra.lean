import AdS4CFT3.D4FluxActualSphericalStarSign

/-! # Actual spherical Hodge star on true ambient tangential polynomial forms

With the orientation fixed by the outward normal, spherical
Hodge star of a tangential grade-p form is (-1)^p R *_8.
All identities refer to the genuine polynomial exterior
algebra. The radial Cartan relation and the true complement
star imply its square is r² times the original tangential form,
which is exactly the identity upon Haar sphere restriction.
The ambient exterior and codifferential signs are established
at every grade before passing to the angular star. This is
the missing algebraic link from the actual coexact tower to
the full 11-dimensional C₃ Proca equation. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTangentialSphereStar
set_option maxHeartbeats 150000
open D4FluxAmbientFormOscillator (Axis End degree euler exterior codiff radial wedgeRadial
  compose_apply d_squared r_squared cartan)
open D4FluxAmbientFormGradeShift (degree_radial euler_exterior euler_radial)
open D4FluxAmbientDualRadialOscillator (radiusSquare degree_codiff euler_radiusSquare)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (S hodge complement comp_card)
open D4FluxActualAmbientHodgeDeRham (hodge_degree parity parity_grade hodge_wedge_tensor
  hodge_contract_tensor hodge_coordinate_commute hodge_derivative_commute parity_derivative_commute
  hodge_euler part part_decomp part_wrong_grade hodge_part_tensor_square)
open D4FluxActualMiddleHodgeFischerParity (parity_coordinate_commute xr_rx)
open D4FluxActualSphericalFormHodgeLaplacian (tangentProject tangentProject_apply tangentProject_wedge
  sphereD sphereD_apply sphereD_grade sphereD_tangent radius_radial)
open D4FluxActualHaarFormHilbertRestriction (H restrict restrict_radius)

theorem hodge_square_grade {p:ℕ} {T:Form} (h:degree actual T=(p:ℂ) • T):
    hodge (hodge T)=(-1:ℂ)^(p*(8-p)) • T:=by
  calc
    _=∑s:S,hodge (hodge (part s T)):=by rw [←map_sum,←map_sum,part_decomp]
    _=∑s:S,(-1:ℂ)^(p*(8-p)) • part s T:=by
      apply Finset.sum_congr rfl;intro s _
      rw [hodge_part_tensor_square]
      by_cases H:s.card=p
      · rw [H,show (complement s).card=8-p by have E:=comp_card s;omega]
      · rw [part_wrong_grade h H,smul_zero,smul_zero]
    _=_:=by rw [←Finset.smul_sum,part_decomp]
theorem star_grade {p:ℕ} (hp:p≤8) {T:Form} (h:degree actual T=(p:ℂ) • T):
    degree actual (hodge T)=((8-p:ℕ):ℂ) • hodge T:=by
  rw [hodge_degree,h,map_smul,Nat.cast_sub hp]
  push_cast
  module
def sphereStar (p:ℕ):End Form:=(-1:ℂ)^p • (radial actual).comp hodge
theorem sphereStar_apply (p:ℕ) (T:Form):sphereStar p T=(-1:ℂ)^p • radial actual (hodge T):=rfl
theorem sphereStar_radial (p:ℕ) (T:Form):radial actual (sphereStar p T)=0:=by
  rw [sphereStar_apply,map_smul,r_squared,smul_zero]
theorem sphereStar_grade {p:ℕ} (hp:p≤7) {T:Form} (h:degree actual T=(p:ℂ) • T):
    degree actual (sphereStar p T)=((7-p:ℕ):ℂ) • sphereStar p T:=by
  have H:=star_grade (p:=p) (by omega) h
  rw [sphereStar_apply,map_smul,degree_radial,H,map_smul,Nat.cast_sub (show p≤8 by omega),Nat.cast_sub hp]
  push_cast
  module <;>ring
theorem star_wedge_zero {p:ℕ} {T:Form} (hd:degree actual T=(p:ℂ) • T) (hr:radial actual T=0):
    wedgeRadial actual (hodge T)=0:=by
  have E:=star_radial hd
  rw [hr,map_zero,eq_comm,neg_eq_zero] at E
  exact (smul_eq_zero.mp E).resolve_left (pow_ne_zero _ (by norm_num))
theorem project_star_zero {p:ℕ} {T:Form} (hd:degree actual T=(p:ℂ) • T) (hr:radial actual T=0):
    tangentProject (hodge T)=0:=by
  have E:=xr_rx (hodge T)
  rw [star_wedge_zero hd hr,map_zero,add_zero] at E
  rw [tangentProject_apply,E,sub_self]
theorem star_ext_from_codiff {p:ℕ} {T:Form} (h:degree actual T=(p:ℂ) • T):
    exterior actual (hodge T)= -((-1:ℂ)^p • hodge (codiff actual T)):=by
  rw [star_codiff h,smul_neg,smul_smul,sign_squared,one_smul,neg_neg]

end D4FluxActualTangentialSphereStar
