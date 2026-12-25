import AdS4CFT3.D4FluxActualFormCartanShellRank
import AdS4CFT3.D4FluxActualChargedHodgeShellTrace

/-! # Genuine middle Hodge trace on every independent Cartan shell

The actual real Hodge star preserves all four simultaneous
plane eigenconditions in grade four. Its actual restricted
trace is computed in the genuine finite four-weight null
tensor basis. The polynomial factor contributes its
diagonal identity coefficient; the trace is the sum of
the original exterior Hodge diagonal on precisely the
selected four-character labels. This is needed to count
the two signed curl branches without falsely assuming
that their ranks agree at each fixed Cartan weight.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanHodgeTrace
open D4FluxActualFormCartanShellRank (formCartanShell CartanFormLabel jointLabels labelEmbed labelEmbed_inj true_form_shell_span label_range)
open D4FluxActualFormCartanGenerator (formCartan formCartan_hodge)
open D4FluxActualAmbientHodgeDeRham (hodge_euler hodge_middle_grade hodge_middle_square)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxActualChargedHodgeShellTrace (exteriorDiagonal null_tensor_diagonal)
open D4FluxActualNullCoframeTransform (nullTensorBasis)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientTangentialHarmonicFormLift (homogeneous_mem)
open D4FluxAmbientFormOscillator (degree euler)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def cartanShellFamily (n p:ℕ) (q:Fin 4→ℤ):CartanFormLabel n p q→Form:=
  nullTensorBasis ∘ labelEmbed n p q

theorem cartanShellFamily_independent (n p:ℕ) (q:Fin 4→ℤ):
    LinearIndependent ℂ (cartanShellFamily n p q):=
  nullTensorBasis.linearIndependent.comp _ (labelEmbed_inj n p q)

theorem cartanShellFamily_span (n p:ℕ) (q:Fin 4→ℤ):
    formCartanShell n p q=Submodule.span ℂ (Set.range (cartanShellFamily n p q)):=by
  rw [true_form_shell_span,label_range]
  rfl

def cartanShellBasis (n p:ℕ) (q:Fin 4→ℤ):Module.Basis (CartanFormLabel n p q) ℂ (formCartanShell n p q):=
  (Module.Basis.span (cartanShellFamily_independent n p q)).map
    (LinearEquiv.ofEq _ _ (cartanShellFamily_span n p q).symm)

theorem cartanShellBasis_value (n p:ℕ) (q:Fin 4→ℤ) (i:CartanFormLabel n p q):
    (cartanShellBasis n p q i).val=nullTensorBasis (labelEmbed n p q i):=by
  rw [cartanShellBasis,Module.Basis.map_apply]
  exact Module.Basis.coe_span_apply (cartanShellFamily_independent n p q) i

theorem cartanShellBasis_repr (n p:ℕ) (q:Fin 4→ℤ) (T:formCartanShell n p q) (i:CartanFormLabel n p q):
    (cartanShellBasis n p q).repr T i=nullTensorBasis.repr T.val (labelEmbed n p q i):=by
  have E:(cartanShellBasis n p q).coord i=(nullTensorBasis.coord (labelEmbed n p q i)).comp (formCartanShell n p q).subtype:=by
    apply (cartanShellBasis n p q).ext
    intro j
    rw [LinearMap.comp_apply,Module.Basis.coord_apply,Module.Basis.repr_self_apply,
      Submodule.subtype_apply,cartanShellBasis_value,Module.Basis.coord_apply,Module.Basis.repr_self_apply]
    by_cases H:j=i
    · subst j;simp
    · have W:labelEmbed n p q j≠labelEmbed n p q i:=fun E=>H (labelEmbed_inj n p q E)
      rw [if_neg H,if_neg W]
  exact DFunLike.congr_fun E T

def cartanShellStar (n:ℕ) (q:Fin 4→ℤ):formCartanShell n 4 q→ₗ[ℂ]formCartanShell n 4 q where
  toFun T:=⟨hodge T.val,⟨(homogeneous_mem actual _ _ _).mpr ⟨by
      rw [←hodge_euler,((homogeneous_mem actual _ _ _).mp T.2.1).1,map_smul],
      hodge_middle_grade ((homogeneous_mem actual _ _ _).mp T.2.1).2⟩,
      formCartan_hodge T.2.2 ((homogeneous_mem actual _ _ _).mp T.2.1).2⟩⟩
  map_add' T U:=Subtype.ext (map_add _ _ _)
  map_smul' a T:=Subtype.ext (map_smul _ _ _)

theorem cartanShellStar_involution (n:ℕ) (q:Fin 4→ℤ) (T:formCartanShell n 4 q):
    cartanShellStar n q (cartanShellStar n q T)=T:=
  Subtype.ext (hodge_middle_square ((homogeneous_mem actual _ _ _).mp T.2.1).2)

theorem actual_cartan_shell_trace (n:ℕ) (q:Fin 4→ℤ):
    LinearMap.trace ℂ (formCartanShell n 4 q) (cartanShellStar n q)=
      ∑i:CartanFormLabel n 4 q,exteriorDiagonal i.val.2.val:=by
  rw [LinearMap.trace_eq_matrix_trace ℂ (cartanShellBasis n 4 q),Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,cartanShellBasis_repr]
  change nullTensorBasis.repr (hodge (cartanShellBasis n 4 q i).val) (labelEmbed n 4 q i)=_
  rw [cartanShellBasis_value,null_tensor_diagonal]
  rfl

end D4FluxActualFormCartanHodgeTrace
#print axioms AdS4CFT3.D4FluxActualFormCartanHodgeTrace.actual_cartan_shell_trace
