import AdS4CFT3.D4FluxActualFormCartanDoubleFischer
import AdS4CFT3.D4FluxActualSignedChargedDoubleFischer

/-! # Actual signed middle-form second-order Fischer split at full Cartan weight

The original dδ map reverses actual middle Hodge sign,
as does the genuine mixed lift. Both retain each of the
four independent real rotation eigencharacters. The real
Hodge-sensitive second-order retraction and kernel
equivalence therefore restrict to the complete Cartan
sector with opposite-sign lower joint component.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanSignedDoubleFischer
open D4FluxActualFormCartanDoubleFischer (Harm Double Joint doubleMap doubleSection)
open D4FluxActualSignedChargedFischer (eigen eigen_mem opposite_eps)
open D4FluxActualMiddleHodgeFischerParity (star_dc_neg star_mixed_neg)
open D4FluxActualClosedMiddleFormSplit (eps)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxAmbientFormOscillator (exterior codiff)
open D4FluxAmbientFormExactDCSplit (dcKernel_mem splitSection)
open D4FluxAmbientHarmonicFormSpaces (harmonic_mem)
open D4FluxAmbientTangentialHarmonicFormLift (closed_mem)
open D4FluxAmbientMixedHarmonicLift (mixedScale mixed dc_mixed)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

abbrev SHarm (n:ℂ) (h:Bool) (q:Fin 4→ℤ):=eigen (Harm n 4 q) h
abbrev SDouble (n:ℂ) (h:Bool) (q:Fin 4→ℤ):=eigen (Double n 4 q) h
abbrev SJoint (n:ℂ) (h:Bool) (q:Fin 4→ℤ):=eigen (Joint n 4 q) h

def signedDcCartanMap (m:ℂ) (h:Bool) (q:Fin 4→ℤ):SHarm (m+2) h q→ₗ[ℂ]SJoint m (!h) q where
  toFun T:=⟨exterior actual (codiff actual T.val),(eigen_mem _ _ _).mpr ⟨
    (doubleMap m 4 q ⟨T.val,T.2.1⟩).2,by
      have E:=(eigen_mem _ _ _).mp T.2
      have H:=(harmonic_mem actual _ _ _).mp E.1.1
      rw [star_dc_neg H.1.2 H.2,E.2,map_smul,map_smul,opposite_eps]
      module⟩⟩
  map_add' T U:=Subtype.ext (by simp [map_add])
  map_smul' a T:=Subtype.ext (by simp [map_smul])

def signedDcCartanSection (m:ℂ) (h:Bool) (q:Fin 4→ℤ) (hm:m+4≠0):SJoint m (!h) q→ₗ[ℂ]SHarm (m+2) h q where
  toFun T:=⟨(doubleSection m 4 q hm ⟨T.val,T.2.1⟩).val,(eigen_mem _ _ _).mpr ⟨
    (doubleSection m 4 q hm ⟨T.val,T.2.1⟩).2,by
      have D:=((closed_mem actual _ _ _).mp T.2.1.1).1.1.2
      change hodge ((mixedScale m 4)⁻¹ • mixed actual m 4 T.val)=
        eps h • ((mixedScale m 4)⁻¹ • mixed actual m 4 T.val)
      rw [map_smul,star_mixed_neg hm D,((eigen_mem _ _ _).mp T.2).2,map_smul,opposite_eps]
      module⟩⟩
  map_add' T U:=Subtype.ext (by
    change (mixedScale m 4)⁻¹ • mixed actual m 4 (T.val+U.val)=
      (mixedScale m 4)⁻¹ • mixed actual m 4 T.val+(mixedScale m 4)⁻¹ • mixed actual m 4 U.val
    rw [map_add,smul_add])
  map_smul' a T:=Subtype.ext (by
    change (mixedScale m 4)⁻¹ • mixed actual m 4 (a • T.val)=a • ((mixedScale m 4)⁻¹ • mixed actual m 4 T.val)
    rw [map_smul,smul_comm])

theorem true_signed_dc_cartan_retract (m:ℂ) (h:Bool) (q:Fin 4→ℤ) (hm:m+4≠0)
    (hs:mixedScale m 4≠0) (T:SJoint m (!h) q):
    signedDcCartanMap m h q (signedDcCartanSection m h q hm T)=T:=by
  apply Subtype.ext
  change exterior actual (codiff actual ((mixedScale m 4)⁻¹ • mixed actual m 4 T.val))=T.val
  rw [map_smul,map_smul,dc_mixed actual T.2.1.1,smul_smul,inv_mul_cancel₀ hs,one_smul]

def signedDcCartanKer (m:ℂ) (h:Bool) (q:Fin 4→ℤ):
    LinearMap.ker (signedDcCartanMap m h q)≃ₗ[ℂ]SDouble (m+2) h q where
  toFun T:=⟨T.val.val,⟨⟨(dcKernel_mem actual _ _ _).mpr
    ⟨T.val.2.1.1,congrArg (fun z:SJoint m (!h) q=>z.val) T.2⟩,T.val.2.1.2⟩,T.val.2.2⟩⟩
  invFun T:=⟨⟨T.val,⟨⟨((dcKernel_mem actual _ _ _).mp T.2.1.1).1,T.2.1.2⟩,T.2.2⟩⟩,
    Subtype.ext ((dcKernel_mem actual _ _ _).mp T.2.1.1).2⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' a T:=Subtype.ext rfl

def true_signed_Cartan_double_fischer (m:ℂ) (h:Bool) (q:Fin 4→ℤ) (hm:m+4≠0) (hs:mixedScale m 4≠0):
    SHarm (m+2) h q≃ₗ[ℂ](SDouble (m+2) h q×SJoint m (!h) q):=
  (splitSection (U:=↥(SHarm (m+2) h q)) (W:=↥(SJoint m (!h) q))
    (signedDcCartanMap m h q) (signedDcCartanSection m h q hm)
    (true_signed_dc_cartan_retract m h q hm hs)).trans
    (LinearEquiv.prodCongr (signedDcCartanKer m h q) (LinearEquiv.refl ℂ (↥(SJoint m (!h) q))))

end D4FluxActualFormCartanSignedDoubleFischer
#print axioms AdS4CFT3.D4FluxActualFormCartanSignedDoubleFischer.true_signed_Cartan_double_fischer
