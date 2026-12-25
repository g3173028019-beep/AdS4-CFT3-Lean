import AdS4CFT3.D4FluxActualFormCartanDoubleFischer
import AdS4CFT3.D4FluxAmbientFormExactFirstOrderSplit

/-! # Actual full Cartan first-order and four-piece harmonic Fischer splitting

The original d,δ map on the double kernel takes values
in the two genuine joint kernels. Its actual first-order
section is the radial and wedge-normal combination.
Both operations preserve the four independent real
plane charges, so its original exact retraction and
kernel equivalence restrict to the full Cartan sector.
Combined with the true selected second-order component,
this is a genuine four-piece decomposition of the
actual harmonic exterior-form sector.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanFirstFischer
open D4FluxActualFormCartanDoubleFischer (Joint Double Harm Pair true_form_double_fischer)
open D4FluxActualFormCartanGenerator (formCartan true_form_cartan_map plane_d plane_c plane_radial plane_wedge)
open D4FluxAmbientFormOscillator (exterior codiff radial wedgeRadial)
open D4FluxAmbientTangentialHarmonicFormLift (closedCoclosed closed_mem)
open D4FluxAmbientHarmonicFormSpaces
  (harmonic_mem closed_harmonic joint_d_radial joint_d_wedge joint_c_radial joint_c_wedge)
open D4FluxAmbientFormExactDCSplit (dcKernel_mem splitSection)
open D4FluxAmbientFormExactFirstOrderSplit (firstMap firstSection)
open D4FluxAmbientMixedHarmonicLift (mixedScale)
open D4FluxActualAmbientExteriorForms (Form actual)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def firstMapCartan (n p:ℂ) (q:Fin 4→ℤ):Double n p q→ₗ[ℂ]Pair n p q where
  toFun T:=⟨⟨exterior actual T.val,(firstMap actual n p ⟨T.val,T.2.1⟩).1.2,true_form_cartan_map plane_d T.2.2⟩,
    ⟨codiff actual T.val,(firstMap actual n p ⟨T.val,T.2.1⟩).2.2,true_form_cartan_map plane_c T.2.2⟩⟩
  map_add' T U:=Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext (map_add _ _ _))
  map_smul' a T:=Prod.ext (Subtype.ext (map_smul _ _ _)) (Subtype.ext (map_smul _ _ _))

def firstSectionCartan (n p:ℂ) (q:Fin 4→ℤ):Pair n p q→ₗ[ℂ]Double n p q where
  toFun uv:=⟨(firstSection actual n p (⟨uv.1.val,uv.1.2.1⟩,⟨uv.2.val,uv.2.2.1⟩)).val,
    ⟨(firstSection actual n p (⟨uv.1.val,uv.1.2.1⟩,⟨uv.2.val,uv.2.2.1⟩)).2,
      (formCartan q).add_mem
        ((formCartan q).smul_mem _ (true_form_cartan_map plane_radial uv.1.2.2))
        ((formCartan q).smul_mem _ (true_form_cartan_map plane_wedge uv.2.2.2))⟩⟩
  map_add' uv wz:=by
    apply Subtype.ext
    change (n+p)⁻¹ • radial actual (uv.1.val+wz.1.val)+(n+8-p)⁻¹ • wedgeRadial actual (uv.2.val+wz.2.val)=
      ((n+p)⁻¹ • radial actual uv.1.val+(n+8-p)⁻¹ • wedgeRadial actual uv.2.val)+
      ((n+p)⁻¹ • radial actual wz.1.val+(n+8-p)⁻¹ • wedgeRadial actual wz.2.val)
    simp only [map_add,smul_add]
    abel
  map_smul' a uv:=by
    apply Subtype.ext
    change (n+p)⁻¹ • radial actual (a • uv.1.val)+(n+8-p)⁻¹ • wedgeRadial actual (a • uv.2.val)=
      a • ((n+p)⁻¹ • radial actual uv.1.val+(n+8-p)⁻¹ • wedgeRadial actual uv.2.val)
    simp only [map_smul,smul_add,smul_smul]
    rw [mul_comm (n+p)⁻¹ a,mul_comm (n+8-p)⁻¹ a]

theorem firstRetractCartan (n p:ℂ) (q:Fin 4→ℤ) (hp:n+p≠0) (hn:n+8-p≠0) (uv:Pair n p q):
    firstMapCartan n p q (firstSectionCartan n p q uv)=uv:=by
  rcases uv with ⟨u,v⟩
  apply Prod.ext <;>apply Subtype.ext
  · change exterior actual ((n+p)⁻¹ • radial actual u.val+(n+8-p)⁻¹ • wedgeRadial actual v.val)=u.val
    rw [map_add,map_smul,map_smul,joint_d_radial actual u.2.1,joint_d_wedge actual v.2.1,smul_zero,add_zero,
      show n-1+(p+1)=n+p by ring,smul_smul,inv_mul_cancel₀ hp,one_smul]
  · change codiff actual ((n+p)⁻¹ • radial actual u.val+(n+8-p)⁻¹ • wedgeRadial actual v.val)=v.val
    rw [map_add,map_smul,map_smul,joint_c_radial actual u.2.1,joint_c_wedge actual v.2.1,smul_zero,zero_add,
      show n-1+8-(p-1)=n+8-p by ring,smul_smul,inv_mul_cancel₀ hn,one_smul]

def firstKerCartan (n p:ℂ) (q:Fin 4→ℤ):
    LinearMap.ker (firstMapCartan n p q)≃ₗ[ℂ]Joint n p q where
  toFun T:=⟨T.val.val,⟨by
    have D:exterior actual T.val.val=0:=congrArg (fun v:Pair n p q=>v.1.val) T.2
    have C:codiff actual T.val.val=0:=congrArg (fun v:Pair n p q=>v.2.val) T.2
    exact (closed_mem actual _ _ _).mpr
      ⟨⟨((harmonic_mem actual _ _ _).mp ((dcKernel_mem actual _ _ _).mp T.val.2.1).1).1,D⟩,C⟩,
      T.val.2.2⟩⟩
  invFun T:=⟨⟨T.val,⟨(dcKernel_mem actual _ _ _).mpr
    ⟨closed_harmonic actual T.2.1,by rw [((closed_mem actual _ _ _).mp T.2.1).2,map_zero]⟩,T.2.2⟩⟩,by
      apply Prod.ext <;>apply Subtype.ext
      · exact ((closed_mem actual _ _ _).mp T.2.1).1.2
      · exact ((closed_mem actual _ _ _).mp T.2.1).2⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' a T:=Subtype.ext rfl

def true_form_first_fischer (n p:ℂ) (q:Fin 4→ℤ) (hp:n+p≠0) (hn:n+8-p≠0):
    Double n p q≃ₗ[ℂ](Joint n p q×Pair n p q):=
  (splitSection (U:=↥(Double n p q)) (W:=Pair n p q)
    (firstMapCartan n p q) (firstSectionCartan n p q) (firstRetractCartan n p q hp hn)).trans
    (LinearEquiv.prodCongr (firstKerCartan n p q) (LinearEquiv.refl ℂ (Pair n p q)))

def true_form_Cartan_fischer (m p:ℂ) (q:Fin 4→ℤ) (hm:m+4≠0) (hs:mixedScale m p≠0)
    (hp:m+2+p≠0) (hn:m+2+8-p≠0):
    Harm (m+2) p q≃ₗ[ℂ]((Joint (m+2) p q×Pair (m+2) p q)×Joint m p q):=
  (true_form_double_fischer m p q hm hs).trans
    (LinearEquiv.prodCongr (true_form_first_fischer (m+2) p q hp hn) (LinearEquiv.refl ℂ (↥(Joint m p q))))

end D4FluxActualFormCartanFirstFischer
#print axioms AdS4CFT3.D4FluxActualFormCartanFirstFischer.true_form_Cartan_fischer
