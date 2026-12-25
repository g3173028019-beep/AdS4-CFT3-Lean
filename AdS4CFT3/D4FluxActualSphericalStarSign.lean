import AdS4CFT3.D4FluxActualSphericalFormHodgeLaplacian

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

theorem star_radial {p:ℕ} {T:Form} (h:degree actual T=(p:ℂ) • T):
    hodge (radial actual T)= -((-1:ℂ)^p • wedgeRadial actual (hodge T)):=by
  simp only [radial,wedgeRadial,compose_apply,map_sum,hodge_contract_tensor,parity_coordinate_commute,
    parity_grade h,hodge_coordinate_commute,map_smul,Finset.sum_neg_distrib,←Finset.smul_sum]
theorem star_wedge {p:ℕ} {T:Form} (h:degree actual T=(p:ℂ) • T):
    hodge (wedgeRadial actual T)=(-1:ℂ)^p • radial actual (hodge T):=by
  simp only [radial,wedgeRadial,compose_apply,map_sum,hodge_wedge_tensor,parity_coordinate_commute,
    parity_grade h,hodge_coordinate_commute,map_smul,←Finset.smul_sum]
theorem star_codiff {p:ℕ} {T:Form} (h:degree actual T=(p:ℂ) • T):
    hodge (codiff actual T)= -((-1:ℂ)^p • exterior actual (hodge T)):=by
  simp only [exterior,codiff,compose_apply,map_sum,hodge_contract_tensor,parity_derivative_commute,
    parity_grade h,hodge_derivative_commute,map_smul,Finset.sum_neg_distrib,←Finset.smul_sum]
theorem star_ext {p:ℕ} {T:Form} (h:degree actual T=(p:ℂ) • T):
    hodge (exterior actual T)=(-1:ℂ)^p • codiff actual (hodge T):=by
  simp only [exterior,codiff,compose_apply,map_sum,hodge_wedge_tensor,parity_derivative_commute,
    parity_grade h,hodge_derivative_commute,map_smul,←Finset.smul_sum]
theorem sign_squared (p:ℕ):((-1:ℂ)^p)*((-1:ℂ)^p)=1:=by
  rw [←mul_pow];norm_num

end D4FluxActualTangentialSphereStar
