import AdS4CFT3.D4FluxActualMiddleHodgeFischerParity
import AdS4CFT3.D4FluxActualHaarWeakTangentFormSpectrum

/-! # Genuine spherical coexact p-form eigenvalues from ambient de Rham calculus

For a tangential polynomial exterior form Y, the pullback of
its ambient exterior derivative to the sphere is represented
at r²=1 by r²dY−X R dY, where X is wedge with the actual
normal and R contraction with that normal. This normal projection
is genuinely tangential. The actual spherical divergence on
a tangential form agrees with ambient contraction of its
Cartesian derivative. For a degree-ℓ harmonic tangential
p-form Y, codifferential vanishes, R dY=(ℓ+p)Y by Cartan,
and δ(r² dY−X R dY)=−(ℓ+p)(ℓ+6−p)Y by the true dual Cartan
and radius-square derivatives. Hence the positive de Rham
Laplacian on every true coexact p-form polynomial layer is
(ℓ+p)(ℓ+6−p), including the needed internal one- and two-form
physics, rather than only the three-form signed curl square. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSphericalFormHodgeLaplacian
open D4FluxAmbientFormOscillator (Axis End radial wedgeRadial exterior codiff lap degree euler compose_apply
  d_c_lap r_squared d_squared wedge_squared c_radial)
open D4FluxAmbientFormGradeShift (degree_exterior degree_radial euler_exterior)
open D4FluxAmbientDualRadialOscillator (radiusSquare degree_wedge_radial degree_radiusSquare
  radius_comm_c radius_comm_x dual_cartan c_radiusSquare d_radiusSquare d_wedge_radial)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientTangentialHarmonicFormLift (tangentHarmonic tangent_mem coclosed_of_tangent
  radial_exterior exterior_mem closed_mem)
open D4FluxActualMiddleHodgeFischerParity (xr_rx)
open D4FluxActualHaarFormHilbertRestriction (H restrict restrict_radius)
open D4FluxActualHaarExteriorAdjoint (normal_adjoint)
open scoped InnerProductSpace

/-- The radius-adjusted actual tangential projection onto the
ambient normal kernel. Its spherical restriction equals the
orthogonal pointwise tangent projection since r²=1. -/
def tangentProject:End Form:=radiusSquare actual-(wedgeRadial actual).comp (radial actual)
theorem tangentProject_apply (T:Form):
    tangentProject T=radiusSquare actual T-wedgeRadial actual (radial actual T):=rfl
theorem radius_radial (T:Form):radial actual (radiusSquare actual T)=radiusSquare actual (radial actual T):=by
  simp only [radial,compose_apply,map_sum,←radius_comm_c,←radius_comm_x]
theorem radius_wedge (T:Form):wedgeRadial actual (radiusSquare actual T)=radiusSquare actual (wedgeRadial actual T):=by
  simp only [wedgeRadial,compose_apply,map_sum,←D4FluxAmbientDualRadialOscillator.radius_comm_w,←radius_comm_x]
theorem tangent_projection (T:Form):radial actual (tangentProject T)=0:=by
  rw [tangentProject_apply,map_sub,radius_radial]
  have E:=xr_rx (radial actual T)
  rw [r_squared,map_zero,zero_add] at E
  rw [E,sub_self]
theorem tangent_projection_identity (p:ℕ) {T:Form} (h:radial actual T=0):
    restrict p (tangentProject T)=restrict p T:=by
  rw [tangentProject_apply,h,map_zero,sub_zero,restrict_radius]
theorem tangentProject_grade {p:ℂ} {T:Form} (h:degree actual T=p • T):
    degree actual (tangentProject T)=p • tangentProject T:=by
  simp only [tangentProject_apply,map_sub,degree_radiusSquare,degree_wedge_radial,
    degree_radial,h,map_smul,map_add]
  module
def sphereD:End Form:=tangentProject.comp (exterior actual)
theorem sphereD_apply (T:Form):sphereD T=radiusSquare actual (exterior actual T)-
    wedgeRadial actual (radial actual (exterior actual T)):=rfl
theorem sphereD_tangent (T:Form):radial actual (sphereD T)=0:=tangent_projection _
theorem sphereD_grade {p:ℂ} {T:Form} (h:degree actual T=p • T):
    degree actual (sphereD T)=(p+1) • sphereD T:=by
  apply tangentProject_grade
  rw [degree_exterior,h,map_smul,add_smul,one_smul]
theorem sphereD_harmonic {n p:ℂ} {T:Form} (h:T∈tangentHarmonic actual n p):
    sphereD T=radiusSquare actual (exterior actual T)-(n+p) • wedgeRadial actual T:=by
  rw [sphereD_apply,radial_exterior actual h,map_smul]
theorem tangentProject_wedge (U:Form):tangentProject (wedgeRadial actual U)=0:=by
  rw [tangentProject_apply]
  have E:=xr_rx U
  have F:radial actual (wedgeRadial actual U)=radiusSquare actual U-wedgeRadial actual (radial actual U):=
    eq_sub_of_add_eq (by simpa [add_comm] using E)
  rw [F,map_sub,wedge_squared,sub_zero,radius_wedge,sub_self]
theorem sphereD_squared (T:Form):sphereD (sphereD T)=0:=by
  change tangentProject (exterior actual (sphereD T))=0
  rw [sphereD_apply,map_sub,d_radiusSquare,d_squared,map_zero,zero_add]
  have H:exterior actual (wedgeRadial actual (radial actual (exterior actual T)))=
      -wedgeRadial actual (exterior actual (radial actual (exterior actual T))):=
    eq_neg_iff_add_eq_zero.mpr (d_wedge_radial actual _)
  rw [H,sub_neg_eq_add]
  simp only [map_add,map_smul,tangentProject_wedge,smul_zero,add_zero]
theorem positive_laplace_eigen {n p:ℂ} {T:Form} (h:T∈tangentHarmonic actual n p):
    -codiff actual (sphereD T)=((n+p)*(n+6-p)) • T:=by
  have H:=(tangent_mem actual _ _ _).mp h
  have D:=exterior_mem actual h
  have C:=((closed_mem actual _ _ _).mp D).2
  have R:=radial_exterior actual h
  have E:=dual_cartan actual T
  rw [coclosed_of_tangent actual h,map_zero,add_zero,H.1.1.1,H.1.1.2,
    ←add_smul,←sub_smul] at E
  rw [sphereD_harmonic h,map_sub,map_smul,c_radiusSquare,C,map_zero,zero_add,R,E]
  module <;>ring
def sphereLap:End Form:=-(codiff actual).comp sphereD
theorem sphereLap_eigen {n p:ℂ} {T:Form} (h:T∈tangentHarmonic actual n p):
    sphereLap T=((n+p)*(n+6-p)) • T:=positive_laplace_eigen h
theorem laplace_positive (n p:ℕ) (hn:0 < n) (hp:1≤p) (hp6:p≤6):
    0 < ((n:ℝ)+(p:ℝ))*((n:ℝ)+6-(p:ℝ)):=by
  have H:(0:ℝ)<n:=by exact_mod_cast hn
  have HP:(p:ℝ)≤6:=by exact_mod_cast hp6
  have P:(0:ℝ)≤p:=Nat.cast_nonneg _
  exact mul_pos (by linarith) (by linarith)
end D4FluxActualSphericalFormHodgeLaplacian
#print axioms AdS4CFT3.D4FluxActualSphericalFormHodgeLaplacian.positive_laplace_eigen
