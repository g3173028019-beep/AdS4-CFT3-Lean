import AdS4CFT3.D4FluxActualCenterRelativeCoordinates
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # The actual C⁴ center-relative split preserves protected matter grading

Each actual center coordinate is the degree-one mean of original
fields; each relative coordinate is the degree-one difference
between a field and that mean. Both inverse polynomial
substitutions preserve the genuine homogeneous matter-degree
submodules. Accordingly the separated classical singleton
coordinates have the original protected scalar weight, not an
independently regraded formal factor. This statement is entirely
at the actual Cartan polynomial level. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualCenterRelativeGrading
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualCenterRelativeCoordinates
variable (N:ℕ)
theorem center_hom (a:Fin 4):(center N a).IsHomogeneous 1:=by
  rw [center]
  apply IsHomogeneous.C_mul
  change (∑i:Fin (N+1),X (i,a))∈homogeneousSubmodule _ ℂ 1
  apply Submodule.sum_mem
  intro i _
  exact isHomogeneous_X _ _
theorem relative_hom (j:Fin N) (a:Fin 4):(relative N j a).IsHomogeneous 1:=by
  change X (j.succ,a)-center N a∈homogeneousSubmodule _ ℂ 1
  exact (homogeneousSubmodule _ ℂ 1).sub_mem (isHomogeneous_X _ _) (center_hom N a)
theorem cX_hom (a:Fin 4):(cX N a).IsHomogeneous 1:=isHomogeneous_X _ _
theorem rX_hom (j:Fin N) (a:Fin 4):(rX N j a).IsHomogeneous 1:=isHomogeneous_X _ _
theorem relValue_hom (i:Fin (N+1)) (a:Fin 4):(relValue N i a).IsHomogeneous 1:=by
  cases i using Fin.cases with
  | succ j=>exact rX_hom N j a
  | zero=>
    change -(∑j:Fin N,rX N j a)∈homogeneousSubmodule _ ℂ 1
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro j _
    exact rX_hom N j a
theorem toFrame_hom {F:Polys (N+1)} {d:ℕ} (H:F.IsHomogeneous d):(toFrame N F).IsHomogeneous d:=by
  have E:=H.aeval (reconstruct N) (n:=1) (fun ia=>(cX_hom N ia.2).add (relValue_hom N ia.1 ia.2))
  rw [one_mul] at E
  exact E
theorem fromFrame_hom {F:Frame N} {d:ℕ} (H:F.IsHomogeneous d):(fromFrame N F).IsHomogeneous d:=by
  have E:=H.aeval (Sum.elim (center N) (fun ja=>relative N ja.1 ja.2)) (n:=1) (fun i=>by
    cases i with
    | inl a=>exact center_hom N a
    | inr ja=>exact relative_hom N ja.1 ja.2)
  rw [one_mul] at E
  exact E
theorem homogeneous_iff_actual (F:Polys (N+1)) (d:ℕ):
    F.IsHomogeneous d ↔ (centerRelativeEquiv N F).IsHomogeneous d:=by
  constructor
  · exact toFrame_hom N
  · intro H
    have E:=fromFrame_hom N H
    change (fromFrame N (toFrame N F)).IsHomogeneous d at E
    rwa [left_inverse N F] at E
def homogeneousEquiv (d:ℕ):
    homogeneousSubmodule (D4FluxActualSingleFlavorPhysicalSelection.Slot (N+1)) ℂ d≃ₗ[ℂ]
      homogeneousSubmodule (FrameVars N) ℂ d where
  toFun F:=⟨toFrame N F.val,toFrame_hom N F.property⟩
  invFun F:=⟨fromFrame N F.val,fromFrame_hom N F.property⟩
  left_inv F:=Subtype.ext (left_inverse N F.val)
  right_inv F:=Subtype.ext (right_inverse N F.val)
  map_add' F G:=Subtype.ext (map_add _ _ _)
  map_smul' a F:=Subtype.ext (map_smul _ _ _)
end AdS4CFT3.D4FluxActualCenterRelativeGrading
#print axioms AdS4CFT3.D4FluxActualCenterRelativeGrading.homogeneousEquiv
