import AdS4CFT3.D4FluxActualNullFormGradedShell
import Mathlib.LinearAlgebra.Trace

/-! # Exact true middle Hodge trace on the finite null tensor shell

Restrict the actual Hodge star to the precisely specified
simultaneous Euler, exterior-number and Hopf-charge shell.
The canonical finite shell basis is the actual labelled null
tensor basis already proved independent and spanning. The
trace in that basis involves only the genuine exterior Hodge
matrix diagonal: all polynomial factors have the identical
basis coefficient one. This provides an exact finite
character formula before computing the diagonal's individual
signs, and without treating the exterior contribution as a
scalar angular monomial weight. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualChargedHodgeShellTrace
open D4FluxAmbientFormOscillator (degree euler)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (S hodge hodgeA hodge_tmul)
open D4FluxActualAmbientHodgeDeRham (hodge_middle_grade hodge_euler hodge_middle_square)
open D4FluxActualFormHopfGenerator (charge_hodge)
open D4FluxActualNullCoframeTransform (nullTensorBasis nullPolyBasis nullExbasis nullTensor_apply polynomialTransform)
open D4FluxActualNullFormGradedShell (Index ShellLabel shell shell_mem shell_eq_span labelEmbed labelEmbed_inj
  label_range null_euler_basis null_degree_basis)
open D4FluxActualNullFormBasisCharge (tensorWeight)
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
def shellFamily (n p:ℕ) (q:ℤ):ShellLabel n p q→Form:=
  nullTensorBasis ∘ labelEmbed
theorem shellFamily_independent (n p:ℕ) (q:ℤ):LinearIndependent ℂ (shellFamily n p q):=
  nullTensorBasis.linearIndependent.comp _ labelEmbed_inj
theorem shellFamily_span (n p:ℕ) (q:ℤ):shell n p q=Submodule.span ℂ (Set.range (shellFamily n p q)):=by
  rw [shell_eq_span,label_range]
  rfl
def shellBasis (n p:ℕ) (q:ℤ):Module.Basis (ShellLabel n p q) ℂ (shell n p q):=
  (Module.Basis.span (shellFamily_independent n p q)).map
    (LinearEquiv.ofEq _ _ (shellFamily_span n p q).symm)
theorem shellBasis_value (n p:ℕ) (q:ℤ) (i:ShellLabel n p q):
    (shellBasis n p q i).1=nullTensorBasis (labelEmbed i):=by
  rw [shellBasis,Module.Basis.map_apply]
  exact Module.Basis.coe_span_apply (shellFamily_independent n p q) i
theorem shellBasis_repr (n p:ℕ) (q:ℤ) (T:shell n p q) (i:ShellLabel n p q):
    (shellBasis n p q).repr T i=nullTensorBasis.repr T.1 (labelEmbed i):=by
  have E:(shellBasis n p q).coord i=(nullTensorBasis.coord (labelEmbed i)).comp (shell n p q).subtype:=by
    apply (shellBasis n p q).ext
    intro j
    rw [LinearMap.comp_apply,Module.Basis.coord_apply,Module.Basis.repr_self_apply,
      Submodule.subtype_apply,shellBasis_value,Module.Basis.coord_apply,Module.Basis.repr_self_apply]
    by_cases H:j=i
    · subst j;simp
    · have H':labelEmbed j≠labelEmbed i:=fun E=>H (labelEmbed_inj E)
      rw [if_neg H,if_neg H']
  exact DFunLike.congr_fun E T

def shellStar (n:ℕ) (q:ℤ):shell n 4 q→ₗ[ℂ] shell n 4 q where
  toFun T:=⟨hodge T.1,(shell_mem _ _ _ _).mpr ⟨⟨by
      rw [←hodge_euler,((shell_mem _ _ _ _).mp T.2).1.1,map_smul],
    hodge_middle_grade ((shell_mem _ _ _ _).mp T.2).1.2⟩,
      (D4FluxActualFormHopfGenerator.charge_mem _ _).mp
        (charge_hodge T.2.2 ((shell_mem _ _ _ _).mp T.2).1.2)⟩⟩
  map_add' T U:=Subtype.ext (map_add _ _ _)
  map_smul' r T:=Subtype.ext (map_smul _ _ _)
theorem shellStar_involution (n:ℕ) (q:ℤ) (T:shell n 4 q):shellStar n q (shellStar n q T)=T:=
  Subtype.ext (hodge_middle_square ((shell_mem _ _ _ _).mp T.2).1.2)
def exteriorDiagonal (s:S):ℂ:=nullExbasis.repr (hodgeA (nullExbasis s)) s
theorem null_tensor_diagonal (i:Index):
    nullTensorBasis.repr (hodge (nullTensorBasis i)) i=exteriorDiagonal i.2:=by
  rcases i with ⟨e,s⟩
  rw [nullTensor_apply,hodge_tmul]
  have E:polynomialTransform (MvPolynomial.monomial e 1)=nullPolyBasis e:=by
    rw [D4FluxActualNullCoframeTransform.nullPolyBasis,Module.Basis.map_apply,MvPolynomial.coe_basisMonomials]
    rfl
  rw [E]
  change (nullPolyBasis.tensorProduct nullExbasis).repr (nullPolyBasis e⊗ₜ[ℂ]hodgeA (nullExbasis s)) (e,s)=_
  rw [Module.Basis.tensorProduct_repr_tmul_apply,Module.Basis.repr_self_apply,if_pos rfl,smul_eq_mul,mul_one]
  rfl
theorem actual_shell_trace (n:ℕ) (q:ℤ):
    LinearMap.trace ℂ (shell n 4 q) (shellStar n q)=
      ∑i:ShellLabel n 4 q,exteriorDiagonal i.1.2.1:=by
  rw [LinearMap.trace_eq_matrix_trace ℂ (shellBasis n 4 q),Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,shellBasis_repr]
  change nullTensorBasis.repr (hodge (shellBasis n 4 q i).1) (labelEmbed i)=_
  rw [shellBasis_value,null_tensor_diagonal]
  rfl
end D4FluxActualChargedHodgeShellTrace
#print axioms AdS4CFT3.D4FluxActualChargedHodgeShellTrace.actual_shell_trace
