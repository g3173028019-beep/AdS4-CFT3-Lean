import AdS4CFT3.D4FluxActualSphereStarAlgebra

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

theorem sphereD_hom {n:ℂ} {T:Form} (h:euler actual T=n • T):
    euler actual (sphereD T)=(n+1) • sphereD T:=by
  simp only [sphereD_apply,map_sub,euler_radiusSquare,euler_exterior,h,map_smul,
    D4FluxAmbientDualRadialOscillator.euler_wedge_radial,euler_radial,map_add]
  module
theorem sphere_star_derivative {p:ℕ} {n:ℂ} {T:Form} (hp:p≤8)
    (hd:degree actual T=(p:ℂ) • T) (he:euler actual T=n • T) (hr:radial actual T=0):
    sphereD (sphereStar p T)=radiusSquare actual (radial actual (hodge (codiff actual T))):=by
  have E:=cartan actual (hodge T)
  rw [←hodge_euler,he,map_smul,star_grade hp hd] at E
  have D:exterior actual (radial actual (hodge T))=
      (n+((8-p:ℕ):ℂ)) • hodge T-radial actual (exterior actual (hodge T)):=by
    rw [add_smul];exact eq_sub_of_add_eq (by simpa [add_comm] using E)
  change tangentProject (exterior actual (sphereStar p T))=_
  simp only [sphereStar_apply,map_smul,D,map_sub,project_star_zero hd hr,smul_zero,zero_sub,
    star_ext_from_codiff hd,map_neg,map_smul,neg_neg,smul_smul,smul_neg,sign_squared,one_smul,
    tangentProject_apply,r_squared,map_zero,sub_zero]
theorem sphereStar_square {p:ℕ} (hp:p≤7) {T:Form}
    (hd:degree actual T=(p:ℂ) • T) (hr:radial actual T=0):
    sphereStar (7-p) (sphereStar p T)=radiusSquare actual T:=by
  have G:=star_grade (p:=p) (by omega) hd
  have R:=xr_rx T
  rw [hr,map_zero,zero_add] at R
  simp only [sphereStar_apply,map_smul,star_radial G,hodge_square_grade hd,map_neg,smul_neg,
    smul_smul,neg_smul,R]
  have E: -(((-1:ℂ)^p)*((-1:ℂ)^(7-p))*((-1:ℂ)^(8-p))*((-1:ℂ)^(p*(8-p))))=1:=by
    interval_cases p <;>norm_num
  rw [←neg_smul,←mul_assoc,←mul_assoc,E,one_smul]
theorem sphereStar_square_restrict {p:ℕ} (hp:p≤7) {T:Form}
    (hd:degree actual T=(p:ℂ) • T) (hr:radial actual T=0):
    restrict p (sphereStar (7-p) (sphereStar p T))=restrict p T:=by
  rw [sphereStar_square hp hd hr,restrict_radius]
end D4FluxActualTangentialSphereStar
#print axioms AdS4CFT3.D4FluxActualTangentialSphereStar.sphere_star_derivative
