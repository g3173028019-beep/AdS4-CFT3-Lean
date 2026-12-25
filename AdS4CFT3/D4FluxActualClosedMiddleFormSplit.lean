import AdS4CFT3.D4FluxActualAmbientHodgeDeRham
import AdS4CFT3.D4FluxAmbientTangentialHarmonicFormLift

/-! # Whole homogeneous closed-coclosed middle kernel splits into helicities

This is an exact linear equivalence for every nonnegative degree,
not just the explicit null-polarized representatives of CP54.
The ambient Hodge operation preserves the genuine closed-coclosed
four-form kernel and is an involution there. The two complementary
projectors (1±star)/2 provide its direct positive/negative
decomposition. The checked polynomial radial/de Rham equivalence
then transfers this to every tangential harmonic three-form. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualClosedMiddleFormSplit
set_option maxHeartbeats 700000
open D4FluxAmbientFormOscillator (euler degree exterior codiff radial)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxAmbientTangentialHarmonicFormLift (closedCoclosed closed_mem tangentHarmonic
  exterior_mem radial_mem radial_exterior exterior_radial)
open D4FluxActualAmbientHodgeDeRham (hodge_middle_grade hodge_middle_square hodge_euler hodge_d_middle hodge_c_middle)

def middle (n:ℕ):Submodule ℂ Form:=closedCoclosed actual (n:ℂ) 4
def eps (heavy:Bool):ℂ:=if heavy then 1 else -1
def signed (n:ℕ) (heavy:Bool):Submodule ℂ Form:=
  middle n ⊓ LinearMap.ker (hodge-eps heavy • LinearMap.id)

theorem signed_mem (n:ℕ) (heavy:Bool) (T:Form):
    T∈signed n heavy↔T∈middle n∧hodge T=eps heavy • T:=by
  simp [signed,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]
theorem star_middle {n:ℕ} {T:Form} (h:T∈middle n):hodge T∈middle n:=by
  have H:=(closed_mem actual (n:ℂ) 4 T).mp h
  apply (closed_mem actual _ _ _).mpr
  refine ⟨⟨⟨?_,hodge_middle_grade H.1.1.2⟩,?_⟩,?_⟩
  · rw [←hodge_euler,H.1.1.1,map_smul]
  · have E:=hodge_c_middle H.1.1.2
    rw [H.2,map_zero] at E
    exact neg_eq_zero.mp E.symm
  · rw [←hodge_d_middle H.1.1.2,H.1.2,map_zero]
theorem star_square {n:ℕ} {T:Form} (h:T∈middle n):hodge (hodge T)=T:=
  hodge_middle_square ((closed_mem actual _ _ _).mp h).1.1.2
theorem eps_square (h:Bool):eps h*eps h=1:=by cases h <;>norm_num [eps]

def project (heavy:Bool):Form→ₗ[ℂ] Form:=(1/2:ℂ) • (LinearMap.id+eps heavy • hodge)
theorem project_apply (heavy:Bool) (T:Form):project heavy T=(1/2:ℂ) • (T+eps heavy • hodge T):=rfl
theorem project_signed {n:ℕ} {T:Form} (H:T∈middle n) (heavy:Bool):project heavy T∈signed n heavy:=by
  rw [signed_mem,project_apply]
  refine ⟨(middle n).smul_mem _ ((middle n).add_mem H ((middle n).smul_mem _ (star_middle H))),?_⟩
  rw [map_smul,map_add,map_smul,star_square H]
  simp only [smul_add,smul_smul]
  rw [show eps heavy*((1/2:ℂ)*eps heavy)=(1/2:ℂ) by
    rw [←mul_assoc,mul_comm (eps heavy) (1/2),mul_assoc,eps_square,mul_one]]
  rw [mul_comm (eps heavy) (1/2),add_comm]
theorem project_sum (T:Form):project false T+project true T=T:=by
  rw [project_apply,project_apply,show eps false=(-1:ℂ) from rfl,show eps true=(1:ℂ) from rfl]
  module
theorem project_same {n:ℕ} {T:Form} {heavy:Bool} (h:T∈signed n heavy):project heavy T=T:=by
  rw [project_apply,((signed_mem _ _ _).mp h).2,smul_smul,eps_square,one_smul,←two_smul ℂ T,smul_smul]
  norm_num
theorem project_other {n:ℕ} {T:Form} {heavy:Bool} (h:T∈signed n heavy):project (!heavy) T=0:=by
  rw [project_apply,((signed_mem _ _ _).mp h).2,smul_smul]
  rw [show eps (!heavy)*eps heavy=(-1:ℂ) by cases heavy <;>norm_num [eps],neg_one_smul,add_neg_cancel,smul_zero]

def split (n:ℕ):middle n≃ₗ[ℂ] (signed n false×signed n true) where
  toFun T:=(⟨project false T.1,project_signed T.2 false⟩,
    ⟨project true T.1,project_signed T.2 true⟩)
  invFun uv:=⟨uv.1.1+uv.2.1,(middle n).add_mem
    ((signed_mem _ _ _).mp uv.1.2).1 ((signed_mem _ _ _).mp uv.2.2).1⟩
  left_inv T:=Subtype.ext (project_sum T.1)
  right_inv uv:=by
    rcases uv with ⟨u,v⟩
    apply Prod.ext <;>apply Subtype.ext
    · change project false (u.1+v.1)=u.1
      rw [map_add,project_same u.2,show project false v.1=0 from project_other (n:=n) (heavy:=true) v.2,add_zero]
    · change project true (u.1+v.1)=v.1
      rw [map_add,project_same v.2,show project true u.1=0 from project_other (n:=n) (heavy:=false) u.2,zero_add]
  map_add' T U:=by
    apply Prod.ext <;>apply Subtype.ext <;> exact map_add _ _ _
  map_smul' r T:=by
    apply Prod.ext <;>apply Subtype.ext <;> exact map_smul _ _ _

/-- Degree n+1 tangential harmonic three-forms: derivative followed by
helicity projection, inverse scaled radial contraction of the sum.
Both directions use actual ambient differential operators. -/
def tangentSplit (n:ℕ):tangentHarmonic actual ((n:ℂ)+1) 3≃ₗ[ℂ]
    (signed n false×signed n true):=
  (D4FluxAmbientTangentialHarmonicFormLift.lift actual ((n:ℂ)+1) 3
    (by have H:((n:ℂ)+1+3)=((n+4:ℕ):ℂ):=by push_cast;ring
        rw [H];exact_mod_cast (show n+4≠0 by omega))).trans
    ((show closedCoclosed actual ((n:ℂ)+1-1) (3+1)≃ₗ[ℂ] middle n from
      LinearEquiv.ofEq _ _ (by simp [middle,show (3:ℂ)+1=4 by norm_num])).trans (split n))
end AdS4CFT3.D4FluxActualClosedMiddleFormSplit
#print axioms AdS4CFT3.D4FluxActualClosedMiddleFormSplit.split
#print axioms AdS4CFT3.D4FluxActualClosedMiddleFormSplit.tangentSplit
