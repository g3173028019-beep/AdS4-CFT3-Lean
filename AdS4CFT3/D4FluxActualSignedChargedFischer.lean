import AdS4CFT3.D4FluxActualSignedChargedFirstSection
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
def signedFirstKer (n:ℂ) (h:Bool) (q:ℤ):LinearMap.ker (signedFirstMap n h q)≃ₗ[ℂ] SJoint n h q where
  toFun T:=⟨T.1.1,⟨⟨by
      have D:exterior actual T.1.1=0:=congrArg Subtype.val T.2
      have H:=((harmonic_mem actual _ _ _).mp ((dcKernel_mem actual _ _ _).mp T.1.2.1.1).1).1
      have C:=hodge_d_middle H.2
      rw [D,map_zero,((eigen_mem _ _ _).mp T.1.2).2,map_smul] at C
      exact (closed_mem actual _ _ _).mpr ⟨⟨H,D⟩,(smul_eq_zero.mp C.symm).resolve_left (eps_ne h)⟩,
      T.1.2.1.2⟩,T.1.2.2⟩⟩
  invFun T:=⟨⟨T.1,⟨⟨(dcKernel_mem actual _ _ _).mpr ⟨closed_harmonic actual T.2.1.1,by
    rw [((closed_mem actual _ _ _).mp T.2.1.1).2,map_zero]⟩,T.2.1.2⟩,T.2.2⟩⟩,
    Subtype.ext ((closed_mem actual _ _ _).mp T.2.1.1).1.2⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' r T:=Subtype.ext rfl
def signedFirstEquiv (n:ℂ) (h:Bool) (q:ℤ) (hn:n+4≠0):
    SDouble n h q≃ₗ[ℂ] (SJoint n h q×Joint (n-1) 5 q):=
  (splitSection (U:=↥(SDouble n h q)) (W:=↥(Joint (n-1) 5 q)) (signedFirstMap n h q) (signedFirstSection n h q) (signedFirstRetract n h q hn)).trans
    (LinearEquiv.prodCongr (signedFirstKer n h q) (LinearEquiv.refl ℂ (↥(Joint (n-1) 5 q))))
def signedFischer (m:ℂ) (h:Bool) (q:ℤ) (hm:m+4≠0) (hs:mixedScale m 4≠0) (hn:m+2+4≠0):
    SHarm (m+2) h q≃ₗ[ℂ] ((SJoint (m+2) h q×Joint (m+2-1) 5 q)×SJoint m (!h) q):=
  (signedDcEquiv m h q hm hs).trans
    (LinearEquiv.prodCongr (signedFirstEquiv (m+2) h q hn) (LinearEquiv.refl ℂ (↥(SJoint m (!h) q))))
end D4FluxActualSignedChargedFischer
#print axioms AdS4CFT3.D4FluxActualSignedChargedFischer.signedFischer
