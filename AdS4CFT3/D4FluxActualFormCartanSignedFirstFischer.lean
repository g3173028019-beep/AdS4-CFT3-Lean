import AdS4CFT3.D4FluxActualFormCartanSignedDoubleFischer
import AdS4CFT3.D4FluxActualSignedChargedFischer

/-! # Full-Cartan signed first-order middle-form real Fischer decomposition

In a genuine middle Hodge eigenspace the original d
and δ are related by the actual Hodge operator. Thus
only the degree-(n−1), grade-five actual joint kernel
is the independent first derivative image. The original
Hodge-projected radial section gives its exact
preimage and retains all four Cartan weights. Combining
with the opposite-helicity second-order real mixed
split gives the complete signed Cartan Fischer
decomposition of the original harmonic middle form.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanSignedFirstFischer
open D4FluxActualFormCartanSignedDoubleFischer (SHarm SDouble SJoint true_signed_Cartan_double_fischer)
open D4FluxActualFormCartanDoubleFischer (Joint)
open D4FluxActualFormCartanGenerator (formCartan true_form_cartan_map formCartan_hodge plane_d plane_radial)
open D4FluxActualSignedChargedFischer (eigen eigen_mem eps_ne hodge_double)
open D4FluxActualClosedMiddleFormSplit (eps eps_square project project_apply)
open D4FluxActualAmbientHodgeDeRham (hodge_d_middle hodge_c_middle hodge_middle_square)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxAmbientFormOscillator (exterior codiff radial)
open D4FluxAmbientHarmonicFormSpaces (harmonic_mem closed_harmonic derivative_joint_of_dc_zero joint_d_radial joint_c_radial)
open D4FluxAmbientTangentialHarmonicFormLift (closedCoclosed closed_mem)
open D4FluxAmbientFormExactDCSplit (dcKernel dcKernel_mem splitSection)
open D4FluxAmbientFormExactFirstOrderSplit (radial_section_mem)
open D4FluxAmbientMixedHarmonicLift (mixedScale)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def signedFirstCartanMap (n:ℂ) (h:Bool) (q:Fin 4→ℤ):SDouble n h q→ₗ[ℂ]Joint (n-1) 5 q where
  toFun T:=⟨exterior actual T.val,⟨by
    have E:=derivative_joint_of_dc_zero actual ((dcKernel_mem actual _ _ _).mp T.2.1.1).1
      ((dcKernel_mem actual _ _ _).mp T.2.1.1).2
    rw [show (4:ℂ)+1=5 by norm_num] at E
    exact E,true_form_cartan_map plane_d T.2.1.2⟩⟩
  map_add' T U:=Subtype.ext (map_add _ _ _)
  map_smul' a T:=Subtype.ext (map_smul _ _ _)

theorem signed_double_cartan_project {n:ℂ} {T:Form} (D:T∈dcKernel actual n 4)
    {q:Fin 4→ℤ} (Q:T∈formCartan q) (h:Bool):project h T∈SDouble n h q:=by
  have E:=((harmonic_mem actual _ _ _).mp ((dcKernel_mem actual _ _ _).mp D).1).1.2
  apply (eigen_mem _ _ _).mpr
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [project_apply]
    exact (dcKernel actual n 4).smul_mem _ ((dcKernel actual n 4).add_mem D
      ((dcKernel actual n 4).smul_mem _ (hodge_double D)))
  · rw [project_apply]
    exact (formCartan q).smul_mem _ ((formCartan q).add_mem Q
      ((formCartan q).smul_mem _ (formCartan_hodge Q E)))
  · rw [project_apply,map_smul,map_add,map_smul,hodge_middle_square E]
    simp only [smul_add,smul_smul]
    rw [show eps h*((1/2:ℂ)*eps h)=(1/2:ℂ) by
      rw [←mul_assoc,mul_comm (eps h) (1/2),mul_assoc,eps_square,mul_one]]
    rw [mul_comm (eps h) (1/2),add_comm]

def signedFirstCartanSection (n:ℂ) (h:Bool) (q:Fin 4→ℤ):
    Joint (n-1) 5 q→ₗ[ℂ]SDouble n h q where
  toFun U:=⟨(2/(n+4)) • project h (radial actual U.val),by
    have R:U.val∈closedCoclosed actual (n-1) ((4:ℂ)+1):=by rw [show (4:ℂ)+1=5 by norm_num];exact U.2.1
    exact (SDouble n h q).smul_mem _ (signed_double_cartan_project
      (radial_section_mem actual R) (true_form_cartan_map plane_radial U.2.2) h)⟩
  map_add' U V:=Subtype.ext (by
    change (2/(n+4)) • project h (radial actual (U.val+V.val))=
      (2/(n+4)) • project h (radial actual U.val)+(2/(n+4)) • project h (radial actual V.val)
    rw [map_add,map_add,smul_add])
  map_smul' a U:=Subtype.ext (by
    change (2/(n+4)) • project h (radial actual (a • U.val))=a • ((2/(n+4)) • project h (radial actual U.val))
    rw [map_smul,map_smul,smul_comm])

theorem signedFirstCartan_retract (n:ℂ) (h:Bool) (q:Fin 4→ℤ) (hn:n+4≠0) (U:Joint (n-1) 5 q):
    signedFirstCartanMap n h q (signedFirstCartanSection n h q U)=U:=by
  have R0:U.val∈closedCoclosed actual (n-1) ((4:ℂ)+1):=by rw [show (4:ℂ)+1=5 by norm_num];exact U.2.1
  have R:=radial_section_mem actual R0
  have D:=((harmonic_mem actual _ _ _).mp ((dcKernel_mem actual _ _ _).mp R).1).1.2
  have E:exterior actual (hodge (radial actual U.val))=0:=by
    rw [←neg_eq_zero,←hodge_c_middle D,joint_c_radial actual U.2.1,map_zero]
  apply Subtype.ext
  change exterior actual ((2/(n+4)) • project h (radial actual U.val))=U.val
  rw [map_smul,project_apply,map_smul,map_add,map_smul,E,smul_zero,add_zero,
    joint_d_radial actual U.2.1,smul_smul,smul_smul]
  rw [show (2/(n+4))*(1/2)*(n-1+5)=1 by field_simp <;>ring,one_smul]

def signedFirstCartanKer (n:ℂ) (h:Bool) (q:Fin 4→ℤ):
    LinearMap.ker (signedFirstCartanMap n h q)≃ₗ[ℂ]SJoint n h q where
  toFun T:=⟨T.val.val,⟨⟨by
    have D:exterior actual T.val.val=0:=congrArg (fun z:Joint (n-1) 5 q=>z.val) T.2
    have H:=((harmonic_mem actual _ _ _).mp ((dcKernel_mem actual _ _ _).mp T.val.2.1.1).1).1
    have C:=hodge_d_middle H.2
    rw [D,map_zero,((eigen_mem _ _ _).mp T.val.2).2,map_smul] at C
    exact (closed_mem actual _ _ _).mpr ⟨⟨H,D⟩,(smul_eq_zero.mp C.symm).resolve_left (eps_ne h)⟩,
    T.val.2.1.2⟩,T.val.2.2⟩⟩
  invFun T:=⟨⟨T.val,⟨⟨(dcKernel_mem actual _ _ _).mpr
    ⟨closed_harmonic actual T.2.1.1,by rw [((closed_mem actual _ _ _).mp T.2.1.1).2,map_zero]⟩,
    T.2.1.2⟩,T.2.2⟩⟩,Subtype.ext ((closed_mem actual _ _ _).mp T.2.1.1).1.2⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' a T:=Subtype.ext rfl

def true_signed_Cartan_first_fischer (n:ℂ) (h:Bool) (q:Fin 4→ℤ) (hn:n+4≠0):
    SDouble n h q≃ₗ[ℂ](SJoint n h q×Joint (n-1) 5 q):=
  (splitSection (U:=↥(SDouble n h q)) (W:=↥(Joint (n-1) 5 q))
    (signedFirstCartanMap n h q) (signedFirstCartanSection n h q) (signedFirstCartan_retract n h q hn)).trans
    (LinearEquiv.prodCongr (signedFirstCartanKer n h q) (LinearEquiv.refl ℂ (↥(Joint (n-1) 5 q))))

def true_signed_Cartan_fischer (m:ℂ) (h:Bool) (q:Fin 4→ℤ) (hm:m+4≠0)
    (hs:mixedScale m 4≠0) (hn:m+2+4≠0):
    SHarm (m+2) h q≃ₗ[ℂ]((SJoint (m+2) h q×Joint (m+2-1) 5 q)×SJoint m (!h) q):=
  (true_signed_Cartan_double_fischer m h q hm hs).trans
    (LinearEquiv.prodCongr (true_signed_Cartan_first_fischer (m+2) h q hn) (LinearEquiv.refl ℂ (↥(SJoint m (!h) q))))

end D4FluxActualFormCartanSignedFirstFischer
#print axioms AdS4CFT3.D4FluxActualFormCartanSignedFirstFischer.true_signed_Cartan_fischer
