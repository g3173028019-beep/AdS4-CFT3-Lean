import AdS4CFT3.D4FluxActualClosedMiddleFormSplit

/-! # Exact polynomial tangent three-form curl spectrum and converse

On every actual harmonic homogeneous tangential polynomial
three-form of coefficient degree n+1, the true angular curl
i_x *_8 d preserves that space and squares to (n+4)^2.
The genuine two Hodge middle-form eigenspaces are exactly its
two eigenspaces, connected by inverse exterior/radial maps.
Unlike a mere construction of nonzero representatives, this
proves no other signed frequency occurs in the entire ambient
polynomial harmonic angular layer. The smooth/L² completeness
step still requires the genuine sphere polynomial density and
projection arguments. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTangentThreeCurlConverse
set_option maxRecDepth 3000
set_option maxHeartbeats 600000
open D4FluxAmbientFormOscillator (End radial exterior)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxAmbientTangentialHarmonicFormLift (tangentHarmonic exterior_mem radial_mem exterior_radial radial_exterior)
open D4FluxActualClosedMiddleFormSplit (middle eps signed signed_mem star_middle star_square
  project project_sum project_signed)

def tangent (n:ℕ):Submodule ℂ Form:=tangentHarmonic actual ((n:ℂ)+1) 3
def curlPoly:End Form:=(radial actual).comp (hodge.comp (exterior actual))
def weight (n:ℕ):ℂ:=(n:ℂ)+4
theorem weight_nonzero (n:ℕ):weight n≠0:=by
  unfold weight
  exact_mod_cast (show n+4≠0 by omega)

theorem exterior_middle {n:ℕ} {T:Form} (h:T∈tangent n):exterior actual T∈middle n:=by
  have H:=exterior_mem actual h
  simpa [middle,show (3:ℂ)+1=4 by norm_num] using H
theorem radial_tangent {n:ℕ} {T:Form} (h:T∈middle n):radial actual T∈tangent n:=by
  have H:T∈D4FluxAmbientTangentialHarmonicFormLift.closedCoclosed actual ((n:ℂ)+1-1) (3+1):=by
    simpa [middle,show (3:ℂ)+1=4 by norm_num] using h
  exact radial_mem actual H
theorem deRham_radial_middle {n:ℕ} {T:Form} (h:T∈middle n):
    exterior actual (radial actual T)=weight n • T:=by
  have H:T∈D4FluxAmbientTangentialHarmonicFormLift.closedCoclosed actual ((n:ℂ)+1-1) (3+1):=by
    simpa [middle,show (3:ℂ)+1=4 by norm_num] using h
  have E:=exterior_radial actual H
  rw [show (n:ℂ)+1+3=weight n by unfold weight;ring] at E
  exact E
theorem radial_deRham_tangent {n:ℕ} {T:Form} (h:T∈tangent n):
    radial actual (exterior actual T)=weight n • T:=by
  have E:=radial_exterior actual h
  rw [show (n:ℂ)+1+3=weight n by unfold weight;ring] at E
  exact E
theorem curl_preserves {n:ℕ} {Y:Form} (h:Y∈tangent n):curlPoly Y∈tangent n:=
  radial_tangent (star_middle (exterior_middle h))
theorem curl_square {n:ℕ} {Y:Form} (h:Y∈tangent n):
    curlPoly (curlPoly Y)=weight n^2 • Y:=by
  change radial actual (hodge (exterior actual (radial actual (hodge (exterior actual Y)))))=_
  rw [deRham_radial_middle (star_middle (exterior_middle h)),map_smul,star_square (exterior_middle h),
    map_smul,radial_deRham_tangent h,smul_smul,pow_two]
theorem curl_frequency {n:ℕ} {Y:Form} (h:Y∈tangent n) (hn:Y≠0) {μ:ℂ}
    (he:curlPoly Y=μ • Y):μ=weight n∨μ= -weight n:=by
  have H:=curl_square h
  rw [he,map_smul,he,smul_smul] at H
  have Q:(μ*μ-weight n^2) • Y=0:=by
    calc
      _=(μ*μ) • Y-weight n^2 • Y:=sub_smul _ _ _
      _=0:=by rw [H,sub_self]
  have E:(μ-weight n)*(μ+weight n)=0:=by
    have F:μ*μ-weight n^2=0:=(smul_eq_zero.mp Q).resolve_right hn
    linear_combination F
  rcases mul_eq_zero.mp E with F|F
  · exact Or.inl (sub_eq_zero.mp F)
  · exact Or.inr (eq_neg_iff_add_eq_zero.mpr F)

def curlEigenspace (n:ℕ) (heavy:Bool):Submodule ℂ Form:=
  tangent n ⊓ LinearMap.ker (curlPoly-(eps heavy*weight n) • LinearMap.id)
theorem curl_eigen_mem (n:ℕ) (heavy:Bool) (Y:Form):Y∈curlEigenspace n heavy↔
    Y∈tangent n∧curlPoly Y=(eps heavy*weight n) • Y:=by
  simp [curlEigenspace,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]
theorem radial_signed {n:ℕ} {heavy:Bool} {T:Form} (h:T∈signed n heavy):radial actual T∈curlEigenspace n heavy:=by
  have H:=(signed_mem _ _ _).mp h
  apply (curl_eigen_mem _ _ _).mpr
  refine ⟨radial_tangent H.1,?_⟩
  change radial actual (hodge (exterior actual (radial actual T)))=_
  rw [deRham_radial_middle H.1,map_smul,H.2,map_smul,map_smul,smul_smul,mul_comm]
theorem exterior_signed {n:ℕ} {heavy:Bool} {Y:Form} (h:Y∈curlEigenspace n heavy):
    exterior actual Y∈signed n heavy:=by
  have H:=(curl_eigen_mem _ _ _).mp h
  apply (signed_mem _ _ _).mpr
  refine ⟨exterior_middle H.1,?_⟩
  have E:=congrArg (exterior actual) H.2
  change exterior actual (radial actual (hodge (exterior actual Y)))=
    exterior actual ((eps heavy*weight n) • Y) at E
  rw [deRham_radial_middle (star_middle (exterior_middle H.1)),map_smul,
    mul_comm (eps heavy),←smul_smul] at E
  have Q:weight n • (hodge (exterior actual Y)-eps heavy • exterior actual Y)=0:=by
    calc
      _=weight n • hodge (exterior actual Y)-weight n • eps heavy • exterior actual Y:=smul_sub _ _ _
      _=0:=by rw [E,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp Q).resolve_left (weight_nonzero n))
def exactCurlLayer (n:ℕ) (heavy:Bool):signed n heavy≃ₗ[ℂ] curlEigenspace n heavy where
  toFun T:=⟨radial actual T.1,radial_signed T.2⟩
  invFun Y:=⟨(weight n)⁻¹ • exterior actual Y.1,(signed n heavy).smul_mem _ (exterior_signed Y.2)⟩
  left_inv T:=by
    apply Subtype.ext
    change (weight n)⁻¹ • exterior actual (radial actual T.1)=T.1
    rw [deRham_radial_middle ((signed_mem _ _ _).mp T.2).1,smul_smul,inv_mul_cancel₀ (weight_nonzero n),one_smul]
  right_inv Y:=by
    apply Subtype.ext
    change radial actual ((weight n)⁻¹ • exterior actual Y.1)=Y.1
    rw [map_smul,radial_deRham_tangent ((curl_eigen_mem _ _ _).mp Y.2).1,smul_smul,
      inv_mul_cancel₀ (weight_nonzero n),one_smul]
  map_add' T U:=Subtype.ext (map_add _ _ _)
  map_smul' r T:=Subtype.ext (map_smul _ _ _)
theorem all_tangent_modes {n:ℕ} {Y:Form} (h:Y∈tangent n):
    ∃Yneg∈curlEigenspace n false,∃Ypos∈curlEigenspace n true,Y=Yneg+Ypos:=by
  let T:=exterior actual Y
  have HM:T∈middle n:=exterior_middle h
  refine ⟨(weight n)⁻¹ • radial actual (project false T),
    (curlEigenspace n false).smul_mem _ (radial_signed (project_signed HM false)),
    (weight n)⁻¹ • radial actual (project true T),
    (curlEigenspace n true).smul_mem _ (radial_signed (project_signed HM true)),?_⟩
  rw [←smul_add,←map_add,project_sum]
  change Y=(weight n)⁻¹ • radial actual (exterior actual Y)
  rw [radial_deRham_tangent h,smul_smul,inv_mul_cancel₀ (weight_nonzero n),one_smul]
end D4FluxActualTangentThreeCurlConverse
#print axioms AdS4CFT3.D4FluxActualTangentThreeCurlConverse.curl_frequency
#print axioms AdS4CFT3.D4FluxActualTangentThreeCurlConverse.exactCurlLayer
#print axioms AdS4CFT3.D4FluxActualTangentThreeCurlConverse.all_tangent_modes
