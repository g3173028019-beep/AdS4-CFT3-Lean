import AdS4CFT3.D4FluxActualSignedChargeDecomposition
import AdS4CFT3.D4FluxActualMiddleHodgeFischerParity

/-! # True helicity-sensitive charged Fischer splitting

Unlike the unrefined Hodge split, the mixed second-order lifting
*reverses* helicity. In the first-order double-kernel split, one
independent degree-(n−1), grade-five joint kernel determines both
first derivative images in each signed middle sector: d and δ
are connected by the actual Hodge and eigenvalue. The explicit
section is the Hodge projection of radial insertion with the
factor two correcting its one-half exterior derivative.
Consequently each charged signed harmonic shell splits into
one signed joint kernel, the same grade-five joint kernel in
both signs, and the opposite signed two-degrees-lower joint
kernel. This is the actual charge-sensitive helicity recurrence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 450000
namespace AdS4CFT3.D4FluxActualSignedChargedFischer
open D4FluxAmbientFormOscillator (euler degree exterior codiff radial lap)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxActualAmbientHodgeDeRham (hodge_d_middle hodge_middle_square hodge_c_middle)
open D4FluxAmbientTangentialHarmonicFormLift (closedCoclosed closed_mem)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem closed_harmonic dc_closed
  derivative_joint_of_dc_zero joint_d_radial joint_c_radial)
open D4FluxAmbientFormExactDCSplit (dcKernel dcKernel_mem dcMap dcSection dc_retraction splitSection)
open D4FluxAmbientFormExactFirstOrderSplit (radial_section_mem)
open D4FluxAmbientMixedHarmonicLift (mixedScale mixed mixed_harmonic dc_mixed)
open D4FluxActualClosedMiddleFormSplit (eps eps_square signed signed_mem project project_apply)
open D4FluxActualFormHopfGenerator (charge charge_hodge hopf_d hopf_c hopf_radial hopf_mixed)
open D4FluxActualFormChargeProjection (charge_map)
open D4FluxActualChargedFischerSplit (Joint Double Harm doubleMap doubleSection doubleRetract)
open D4FluxActualChargedHarmonicRank (charged)
open D4FluxActualMiddleHodgeFischerParity (star_harmonic_middle star_dc_neg star_mixed_neg)
theorem opposite_eps (h:Bool):eps (!h)= -eps h:=by cases h <;>norm_num [eps]
def eigen (M:Submodule ℂ Form) (h:Bool):Submodule ℂ Form:=
  M⊓LinearMap.ker (hodge-eps h • LinearMap.id)
theorem eigen_mem (M:Submodule ℂ Form) (h:Bool) (T:Form):
    T∈eigen M h↔T∈M∧hodge T=eps h • T:=by
  simp [eigen,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]
abbrev SHarm (n:ℂ) (h:Bool) (q:ℤ):=eigen (Harm n 4 q) h
abbrev SDouble (n:ℂ) (h:Bool) (q:ℤ):=eigen (Double n 4 q) h
abbrev SJoint (n:ℂ) (h:Bool) (q:ℤ):=eigen (Joint n 4 q) h
theorem eps_ne (h:Bool):eps h≠0:=by cases h <;>norm_num [eps]
theorem hodge_double {n:ℂ} {T:Form} (H:T∈dcKernel actual n 4):hodge T∈dcKernel actual n 4:=by
  have E:=(dcKernel_mem actual _ _ _).mp H
  have P:=(harmonic_mem actual _ _ _).mp E.1
  apply (dcKernel_mem actual _ _ _).mpr
  refine ⟨star_harmonic_middle E.1,?_⟩
  have Q:=star_dc_neg P.1.2 P.2
  rw [E.2,map_zero,eq_comm,neg_eq_zero] at Q
  exact Q

def signedDcMap (m:ℂ) (h:Bool) (q:ℤ):SHarm (m+2) h q→ₗ[ℂ] SJoint m (!h) q where
  toFun T:=⟨exterior actual (codiff actual T.1),(eigen_mem _ _ _).mpr ⟨
    (doubleMap m 4 q ⟨T.1,T.2.1⟩).2,by
      have E:=(eigen_mem _ _ _).mp T.2
      have H:=(harmonic_mem actual _ _ _).mp E.1.1
      rw [star_dc_neg H.1.2 H.2,E.2,map_smul,map_smul,opposite_eps]
      module⟩⟩
  map_add' T U:=Subtype.ext (by simp [map_add])
  map_smul' r T:=Subtype.ext (by simp [map_smul])
def signedDcSection (m:ℂ) (h:Bool) (q:ℤ) (hm:m+4≠0):SJoint m (!h) q→ₗ[ℂ] SHarm (m+2) h q where
  toFun T:=⟨(doubleSection m 4 q hm ⟨T.1,T.2.1⟩).1,(eigen_mem _ _ _).mpr ⟨
    (doubleSection m 4 q hm ⟨T.1,T.2.1⟩).2,by
      have hd:=((closed_mem actual _ _ _).mp T.2.1.1).1.1.2
      change hodge ((mixedScale m 4)⁻¹ • mixed actual m 4 T.1)=
        eps h • ((mixedScale m 4)⁻¹ • mixed actual m 4 T.1)
      rw [map_smul,star_mixed_neg hm hd,((eigen_mem _ _ _).mp T.2).2,map_smul,opposite_eps]
      module⟩⟩
  map_add' T U:=Subtype.ext (by
    change (mixedScale m 4)⁻¹ • mixed actual m 4 (T.1+U.1)=
      (mixedScale m 4)⁻¹ • mixed actual m 4 T.1+(mixedScale m 4)⁻¹ • mixed actual m 4 U.1
    rw [map_add,smul_add])
  map_smul' r T:=Subtype.ext (by
    change (mixedScale m 4)⁻¹ • mixed actual m 4 (r • T.1)=r • ((mixedScale m 4)⁻¹ • mixed actual m 4 T.1)
    rw [map_smul,smul_comm])
theorem signedDcRetract (m:ℂ) (h:Bool) (q:ℤ) (hm:m+4≠0) (hs:mixedScale m 4≠0) (T:SJoint m (!h) q):
    signedDcMap m h q (signedDcSection m h q hm T)=T:=by
  apply Subtype.ext
  change exterior actual (codiff actual ((mixedScale m 4)⁻¹ • mixed actual m 4 T.1))=T.1
  rw [map_smul,map_smul,dc_mixed actual T.2.1.1,smul_smul,inv_mul_cancel₀ hs,one_smul]
def signedDcKer (m:ℂ) (h:Bool) (q:ℤ):LinearMap.ker (signedDcMap m h q)≃ₗ[ℂ] SDouble (m+2) h q where
  toFun T:=⟨T.1.1,⟨⟨(dcKernel_mem actual _ _ _).mpr ⟨T.1.2.1.1,congrArg Subtype.val T.2⟩,
      T.1.2.1.2⟩,T.1.2.2⟩⟩
  invFun T:=⟨⟨T.1,⟨⟨((dcKernel_mem actual _ _ _).mp T.2.1.1).1,T.2.1.2⟩,T.2.2⟩⟩,
    Subtype.ext ((dcKernel_mem actual _ _ _).mp T.2.1.1).2⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' r T:=Subtype.ext rfl
def signedDcEquiv (m:ℂ) (h:Bool) (q:ℤ) (hm:m+4≠0) (hs:mixedScale m 4≠0):
    SHarm (m+2) h q≃ₗ[ℂ] (SDouble (m+2) h q×SJoint m (!h) q):=
  (splitSection (U:=↥(SHarm (m+2) h q)) (W:=↥(SJoint m (!h) q)) (signedDcMap m h q) (signedDcSection m h q hm)
    (signedDcRetract m h q hm hs)).trans
      (LinearEquiv.prodCongr (signedDcKer m h q) (LinearEquiv.refl ℂ (↥(SJoint m (!h) q))))

end D4FluxActualSignedChargedFischer
#print axioms AdS4CFT3.D4FluxActualSignedChargedFischer.signedDcRetract
