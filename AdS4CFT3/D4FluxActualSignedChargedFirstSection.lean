import AdS4CFT3.D4FluxActualSignedChargedDoubleFischer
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
def signedFirstMap (n:ℂ) (h:Bool) (q:ℤ):SDouble n h q→ₗ[ℂ] Joint (n-1) 5 q where
  toFun T:=⟨exterior actual T.1,⟨
    by have E:=derivative_joint_of_dc_zero actual ((dcKernel_mem actual _ _ _).mp T.2.1.1).1
          ((dcKernel_mem actual _ _ _).mp T.2.1.1).2
       rw [show (4:ℂ)+1=5 by norm_num] at E
       exact E,charge_map hopf_d T.2.1.2⟩⟩
  map_add' T U:=Subtype.ext (map_add _ _ _)
  map_smul' r T:=Subtype.ext (map_smul _ _ _)
theorem double_project {n:ℂ} {T:Form} (hT:T∈dcKernel actual n 4) {q:ℤ} (hq:T∈charge q) (h:Bool):
    project h T∈SDouble n h q:=by
  have H:=((harmonic_mem actual _ _ _).mp ((dcKernel_mem actual _ _ _).mp hT).1).1.2
  apply (eigen_mem _ _ _).mpr
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [project_apply]
    exact (dcKernel actual n 4).smul_mem _ ((dcKernel actual n 4).add_mem hT
      ((dcKernel actual n 4).smul_mem _ (hodge_double hT)))
  · rw [project_apply]
    exact (charge q).smul_mem _ ((charge q).add_mem hq ((charge q).smul_mem _ (charge_hodge hq H)))
  · rw [project_apply,map_smul,map_add,map_smul,hodge_middle_square H]
    simp only [smul_add,smul_smul]
    rw [show eps h*((1/2:ℂ)*eps h)=(1/2:ℂ) by
      rw [←mul_assoc,mul_comm (eps h) (1/2),mul_assoc,eps_square,mul_one]]
    rw [mul_comm (eps h) (1/2),add_comm]
def signedFirstSection (n:ℂ) (h:Bool) (q:ℤ):Joint (n-1) 5 q→ₗ[ℂ] SDouble n h q where
  toFun U:=⟨(2/(n+4)) • project h (radial actual U.1),by
    have R:U.1∈closedCoclosed actual (n-1) ((4:ℂ)+1):=by rw [show (4:ℂ)+1=5 by norm_num];exact U.2.1
    exact (SDouble n h q).smul_mem _ (double_project
      (radial_section_mem actual R) (charge_map hopf_radial U.2.2) h)⟩
  map_add' U V:=Subtype.ext (by
    change (2/(n+4)) • project h (radial actual (U.1+V.1))=
      (2/(n+4)) • project h (radial actual U.1)+(2/(n+4)) • project h (radial actual V.1)
    rw [map_add,map_add,smul_add])
  map_smul' r U:=Subtype.ext (by
    change (2/(n+4)) • project h (radial actual (r • U.1))=
      r • ((2/(n+4)) • project h (radial actual U.1))
    rw [map_smul,map_smul,smul_comm])
theorem signedFirstRetract (n:ℂ) (h:Bool) (q:ℤ) (hn:n+4≠0) (U:Joint (n-1) 5 q):
    signedFirstMap n h q (signedFirstSection n h q U)=U:=by
  have R0:U.1∈closedCoclosed actual (n-1) ((4:ℂ)+1):=by rw [show (4:ℂ)+1=5 by norm_num];exact U.2.1
  have R:=radial_section_mem actual R0
  have hd:=((harmonic_mem actual _ _ _).mp ((dcKernel_mem actual _ _ _).mp R).1).1.2
  have E:exterior actual (hodge (radial actual U.1))=0:=by
    rw [←neg_eq_zero,←hodge_c_middle hd,joint_c_radial actual U.2.1,map_zero]
  apply Subtype.ext
  change exterior actual ((2/(n+4)) • project h (radial actual U.1))=U.1
  rw [map_smul,project_apply,map_smul,map_add,map_smul,E,smul_zero,add_zero,
    joint_d_radial actual U.2.1,smul_smul,smul_smul]
  rw [show (2/(n+4))*(1/2)*(n-1+5)=1 by field_simp <;>ring,one_smul]
end D4FluxActualSignedChargedFischer
#print axioms AdS4CFT3.D4FluxActualSignedChargedFischer.signedFirstRetract
