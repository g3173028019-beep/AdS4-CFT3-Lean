import AdS4CFT3.D4FluxActualFormCartanHarmonicRank
import AdS4CFT3.D4FluxAmbientFormExactDCSplit

/-! # True full Cartan second-order differential Fischer component

Restrict the original true dδ map and its explicit real
mixed radial section to the entire four-plane character.
The actual d,δ and mixed operations already preserve the
four separate generators, so the original retraction
remains exact on this specific full-character space.
The kernel equivalence is the genuine harmonic double
differential kernel, not an assumed representation summand.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanDoubleFischer
open D4FluxActualFormCartanGenerator
  (formCartan true_form_cartan_map plane_d plane_c plane_mixed)
open D4FluxAmbientFormOscillator (exterior codiff)
open D4FluxAmbientTangentialHarmonicFormLift (closedCoclosed closed_mem)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem)
open D4FluxAmbientMixedHarmonicLift (mixed mixedScale dc_mixed)
open D4FluxAmbientFormExactDCSplit (dcKernel dcKernel_mem dcMap dcSection splitSection)
open D4FluxActualAmbientExteriorForms (Form actual)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

abbrev Joint (n p:ℂ) (q:Fin 4→ℤ):=closedCoclosed actual n p⊓formCartan q
abbrev Double (n p:ℂ) (q:Fin 4→ℤ):=dcKernel actual n p⊓formCartan q
abbrev Harm (n p:ℂ) (q:Fin 4→ℤ):=harmonic actual n p⊓formCartan q
abbrev Pair (n p:ℂ) (q:Fin 4→ℤ):=Joint (n-1) (p+1) q×Joint (n-1) (p-1) q

def doubleMap (m p:ℂ) (q:Fin 4→ℤ):Harm (m+2) p q→ₗ[ℂ]Joint m p q where
  toFun T:=⟨(dcMap actual m p ⟨T.val,T.2.1⟩).val,
    ⟨(dcMap actual m p ⟨T.val,T.2.1⟩).2,true_form_cartan_map plane_d (true_form_cartan_map plane_c T.2.2)⟩⟩
  map_add' T U:=Subtype.ext (by simp [dcMap,map_add])
  map_smul' a T:=Subtype.ext (by simp [dcMap,map_smul])

def doubleSection (m p:ℂ) (q:Fin 4→ℤ) (hm:m+4≠0):Joint m p q→ₗ[ℂ]Harm (m+2) p q where
  toFun T:=⟨(dcSection actual m p hm ⟨T.val,T.2.1⟩).val,
    ⟨(dcSection actual m p hm ⟨T.val,T.2.1⟩).2,
      (formCartan q).smul_mem _ (true_form_cartan_map (fun a=>plane_mixed a m p) T.2.2)⟩⟩
  map_add' T U:=Subtype.ext (by simp [dcSection,map_add,smul_add])
  map_smul' a T:=Subtype.ext (by
    change (mixedScale m p)⁻¹ • mixed actual m p (a • T.val)=a • ((mixedScale m p)⁻¹ • mixed actual m p T.val)
    rw [map_smul,smul_comm])

theorem doubleRetract (m p:ℂ) (q:Fin 4→ℤ) (hm:m+4≠0) (hs:mixedScale m p≠0) (T:Joint m p q):
    doubleMap m p q (doubleSection m p q hm T)=T:=by
  apply Subtype.ext
  change exterior actual (codiff actual ((mixedScale m p)⁻¹ • mixed actual m p T.val))=T.val
  rw [map_smul,map_smul,dc_mixed actual T.2.1,smul_smul,inv_mul_cancel₀ hs,one_smul]

def doubleKerEquiv (m p:ℂ) (q:Fin 4→ℤ):
    LinearMap.ker (doubleMap m p q)≃ₗ[ℂ]Double (m+2) p q where
  toFun T:=⟨T.val.val,⟨(dcKernel_mem actual _ _ _).mpr
    ⟨T.val.2.1,congrArg (fun z:Joint m p q=>z.val) T.2⟩,T.val.2.2⟩⟩
  invFun T:=⟨⟨T.val,⟨((dcKernel_mem actual _ _ _).mp T.2.1).1,T.2.2⟩⟩,
    Subtype.ext ((dcKernel_mem actual _ _ _).mp T.2.1).2⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' a T:=Subtype.ext rfl

def true_form_double_fischer (m p:ℂ) (q:Fin 4→ℤ) (hm:m+4≠0) (hs:mixedScale m p≠0):
    Harm (m+2) p q≃ₗ[ℂ](Double (m+2) p q×Joint m p q):=
  (splitSection (U:=↥(Harm (m+2) p q)) (W:=↥(Joint m p q))
    (doubleMap m p q) (doubleSection m p q hm) (doubleRetract m p q hm hs)).trans
    (LinearEquiv.prodCongr (doubleKerEquiv m p q) (LinearEquiv.refl ℂ (↥(Joint m p q))))

end D4FluxActualFormCartanDoubleFischer
#print axioms AdS4CFT3.D4FluxActualFormCartanDoubleFischer.true_form_double_fischer
