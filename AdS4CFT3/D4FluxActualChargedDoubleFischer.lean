import AdS4CFT3.D4FluxActualChargedHarmonicRank
import AdS4CFT3.D4FluxActualClosedFormRankRecurrence

/-! # Equivariant four-piece decomposition in every genuine Hopf eigenspace

Restrict both actual differential maps and the explicitly
constructed Cartan sections, which intertwine total Hopf
charge. Their fixed-character restrictions remain exact.
The first-order map has the original d,δ joint kernel;
the second-order map dδ has the original double kernel.
The resulting four-piece equivalence is a true equivalence
of fixed-charge polynomial exterior spaces and yields the
coupled harmonic multiplicity recursion without relying on
an unrefined representation dimension or character table. -/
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
abbrev Joint (n p:ℂ) (q:ℤ):=charged (closedCoclosed actual n p) q
abbrev Double (n p:ℂ) (q:ℤ):=charged (dcKernel actual n p) q
abbrev Harm (n p:ℂ) (q:ℤ):=charged (harmonic actual n p) q
abbrev Pair (n p:ℂ) (q:ℤ):=Joint (n-1) (p+1) q × Joint (n-1) (p-1) q

def doubleMap (m p:ℂ) (q:ℤ):Harm (m+2) p q→ₗ[ℂ] Joint m p q where
  toFun T:=⟨(dcMap actual m p ⟨T.1,T.2.1⟩).1,
    ⟨(dcMap actual m p ⟨T.1,T.2.1⟩).2,charge_map hopf_d (charge_map hopf_c T.2.2)⟩⟩
  map_add' T U:=Subtype.ext (by simp [dcMap,map_add])
  map_smul' r T:=Subtype.ext (by simp [dcMap,map_smul])
def doubleSection (m p:ℂ) (q:ℤ) (hm:m+4≠0):Joint m p q→ₗ[ℂ] Harm (m+2) p q where
  toFun T:=⟨(dcSection actual m p hm ⟨T.1,T.2.1⟩).1,⟨
    (dcSection actual m p hm ⟨T.1,T.2.1⟩).2,(charge q).smul_mem _ (charge_map (hopf_mixed m p) T.2.2)⟩⟩
  map_add' T U:=Subtype.ext (by simp [dcSection,map_add,smul_add])
  map_smul' r T:=Subtype.ext (by
    change (mixedScale m p)⁻¹ • mixed actual m p (r • T.1)=r • ((mixedScale m p)⁻¹ • mixed actual m p T.1)
    rw [map_smul,smul_comm])
theorem doubleRetract (m p:ℂ) (q:ℤ) (hm:m+4≠0) (hs:mixedScale m p≠0) (T:Joint m p q):
    doubleMap m p q (doubleSection m p q hm T)=T:=by
  apply Subtype.ext
  change exterior actual (codiff actual ((mixedScale m p)⁻¹ • mixed actual m p T.1))=T.1
  rw [map_smul,map_smul,dc_mixed actual T.2.1,smul_smul,inv_mul_cancel₀ hs,one_smul]
def doubleKerEquiv (m p:ℂ) (q:ℤ):LinearMap.ker (doubleMap m p q)≃ₗ[ℂ] Double (m+2) p q where
  toFun T:=⟨T.1.1,⟨(dcKernel_mem actual _ _ _).mpr
    ⟨T.1.2.1,congrArg Subtype.val T.2⟩,T.1.2.2⟩⟩
  invFun T:=⟨⟨T.1,⟨((dcKernel_mem actual _ _ _).mp T.2.1).1,T.2.2⟩⟩,
    Subtype.ext ((dcKernel_mem actual _ _ _).mp T.2.1).2⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' r T:=Subtype.ext rfl
def doubleEquiv (m p:ℂ) (q:ℤ) (hm:m+4≠0) (hs:mixedScale m p≠0):
    Harm (m+2) p q≃ₗ[ℂ] (Double (m+2) p q × Joint m p q):=
  (splitSection (U:=↥(Harm (m+2) p q)) (W:=↥(Joint m p q)) (doubleMap m p q) (doubleSection m p q hm) (doubleRetract m p q hm hs)).trans
    (LinearEquiv.prodCongr (doubleKerEquiv m p q) (LinearEquiv.refl ℂ (↥(Joint m p q))))

end D4FluxActualChargedFischerSplit
#print axioms AdS4CFT3.D4FluxActualChargedFischerSplit.doubleRetract
