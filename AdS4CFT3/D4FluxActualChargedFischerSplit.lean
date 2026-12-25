import AdS4CFT3.D4FluxActualChargedDoubleFischer
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 450000
namespace AdS4CFT3.D4FluxActualChargedFischerSplit
open D4FluxAmbientFormOscillator (exterior codiff radial wedgeRadial)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientTangentialHarmonicFormLift (closedCoclosed closed_mem homogeneous)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem closed_harmonic dc_closed
  derivative_joint_of_dc_zero contraction_joint_of_dc_zero joint_d_radial joint_d_wedge joint_c_radial joint_c_wedge)
open D4FluxAmbientMixedHarmonicLift (mixed mixedScale mixedScale_nonzero dc_mixed)
open D4FluxAmbientFormExactDCSplit (dcKernel dcKernel_mem dcMap dcSection dc_retraction splitSection)
open D4FluxAmbientFormExactFirstOrderSplit (firstMap firstSection first_retraction)
open D4FluxActualFormHopfGenerator (charge hopf_d hopf_c hopf_radial hopf_wedge hopf_mixed)
open D4FluxActualFormChargeProjection (charge_map)
open D4FluxActualChargedHarmonicRank (charged charged_finite harmon)
open D4FluxActualClosedFormBoundaryRanks (closed_degree_zero grade_zero_closed grade_top_closed degree_one_dc)
def firstChargeMap (n p:ℂ) (q:ℤ):Double n p q→ₗ[ℂ] Pair n p q where
  toFun T:=(
    ⟨exterior actual T.1,⟨(firstMap actual n p ⟨T.1,T.2.1⟩).1.2,charge_map hopf_d T.2.2⟩⟩,
    ⟨codiff actual T.1,⟨(firstMap actual n p ⟨T.1,T.2.1⟩).2.2,charge_map hopf_c T.2.2⟩⟩)
  map_add' T U:=Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext (map_add _ _ _))
  map_smul' r T:=Prod.ext (Subtype.ext (map_smul _ _ _)) (Subtype.ext (map_smul _ _ _))
def firstChargeSection (n p:ℂ) (q:ℤ):Pair n p q→ₗ[ℂ] Double n p q where
  toFun uv:=⟨(firstSection actual n p (⟨uv.1.1,uv.1.2.1⟩,⟨uv.2.1,uv.2.2.1⟩)).1,
    ⟨(firstSection actual n p (⟨uv.1.1,uv.1.2.1⟩,⟨uv.2.1,uv.2.2.1⟩)).2,
      (charge q).add_mem ((charge q).smul_mem _ (charge_map hopf_radial uv.1.2.2))
        ((charge q).smul_mem _ (charge_map hopf_wedge uv.2.2.2))⟩⟩
  map_add' uv wz:=by
    apply Subtype.ext
    change (n+p)⁻¹ • radial actual (uv.1.1+wz.1.1)+(n+8-p)⁻¹ • wedgeRadial actual (uv.2.1+wz.2.1)=
      ((n+p)⁻¹ • radial actual uv.1.1+(n+8-p)⁻¹ • wedgeRadial actual uv.2.1)+
      ((n+p)⁻¹ • radial actual wz.1.1+(n+8-p)⁻¹ • wedgeRadial actual wz.2.1)
    simp only [map_add,smul_add]
    abel
  map_smul' r uv:=by
    apply Subtype.ext
    change (n+p)⁻¹ • radial actual (r • uv.1.1)+(n+8-p)⁻¹ • wedgeRadial actual (r • uv.2.1)=
      r • ((n+p)⁻¹ • radial actual uv.1.1+(n+8-p)⁻¹ • wedgeRadial actual uv.2.1)
    simp only [map_smul,smul_add,smul_smul]
    rw [mul_comm (n+p)⁻¹ r,mul_comm (n+8-p)⁻¹ r]
theorem firstChargeRetract (n p:ℂ) (q:ℤ) (hp:n+p≠0) (hn:n+8-p≠0) (uv:Pair n p q):
    firstChargeMap n p q (firstChargeSection n p q uv)=uv:=by
  rcases uv with ⟨u,v⟩
  apply Prod.ext <;>apply Subtype.ext
  · change exterior actual ((n+p)⁻¹ • radial actual u.1+(n+8-p)⁻¹ • wedgeRadial actual v.1)=u.1
    rw [map_add,map_smul,map_smul,joint_d_radial actual u.2.1,joint_d_wedge actual v.2.1,smul_zero,add_zero,
      show n-1+(p+1)=n+p by ring,smul_smul,inv_mul_cancel₀ hp,one_smul]
  · change codiff actual ((n+p)⁻¹ • radial actual u.1+(n+8-p)⁻¹ • wedgeRadial actual v.1)=v.1
    rw [map_add,map_smul,map_smul,joint_c_radial actual u.2.1,joint_c_wedge actual v.2.1,smul_zero,zero_add,
      show n-1+8-(p-1)=n+8-p by ring,smul_smul,inv_mul_cancel₀ hn,one_smul]
def firstChargeKerEquiv (n p:ℂ) (q:ℤ):LinearMap.ker (firstChargeMap n p q)≃ₗ[ℂ] Joint n p q where
  toFun T:=⟨T.1.1,⟨by
    have D:exterior actual T.1.1=0:=congrArg (fun v:Pair n p q=>v.1.1) T.2
    have C:codiff actual T.1.1=0:=congrArg (fun v:Pair n p q=>v.2.1) T.2
    exact (closed_mem actual _ _ _).mpr ⟨⟨
      ((harmonic_mem actual _ _ _).mp ((dcKernel_mem actual _ _ _).mp T.1.2.1).1).1,D⟩,C⟩,T.1.2.2⟩⟩
  invFun T:=⟨⟨T.1,⟨(dcKernel_mem actual _ _ _).mpr ⟨closed_harmonic actual T.2.1,by
    rw [((closed_mem actual _ _ _).mp T.2.1).2,map_zero]⟩,T.2.2⟩⟩,by
      apply Prod.ext <;>apply Subtype.ext
      · exact ((closed_mem actual _ _ _).mp T.2.1).1.2
      · exact ((closed_mem actual _ _ _).mp T.2.1).2⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' r T:=Subtype.ext rfl
def firstChargeEquiv (n p:ℂ) (q:ℤ) (hp:n+p≠0) (hn:n+8-p≠0):
    Double n p q≃ₗ[ℂ] (Joint n p q × Pair n p q):=
  (splitSection (U:=↥(Double n p q)) (W:=Pair n p q) (firstChargeMap n p q) (firstChargeSection n p q) (firstChargeRetract n p q hp hn)).trans
    (LinearEquiv.prodCongr (firstChargeKerEquiv n p q) (LinearEquiv.refl ℂ (Pair n p q)))
def harmonicChargeFischer (m p:ℂ) (q:ℤ) (hm:m+4≠0) (hs:mixedScale m p≠0)
    (hp:m+2+p≠0) (hn:m+2+8-p≠0):
    Harm (m+2) p q≃ₗ[ℂ] ((Joint (m+2) p q × Pair (m+2) p q)×Joint m p q):=
  (doubleEquiv m p q hm hs).trans
    (LinearEquiv.prodCongr (firstChargeEquiv (m+2) p q hp hn) (LinearEquiv.refl ℂ (↥(Joint m p q))))
end D4FluxActualChargedFischerSplit
#print axioms AdS4CFT3.D4FluxActualChargedFischerSplit.doubleRetract
#print axioms AdS4CFT3.D4FluxActualChargedFischerSplit.firstChargeRetract
#print axioms AdS4CFT3.D4FluxActualChargedFischerSplit.harmonicChargeFischer
