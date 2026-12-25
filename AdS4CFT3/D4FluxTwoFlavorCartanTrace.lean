import AdS4CFT3.D4FluxTwoFlavorPlethysm
import Mathlib.LinearAlgebra.Trace

/-! # Actual linear trace of flavor Cartan on the finite-rank color-operator space

Construct the operator basis by transporting the supported-polynomial
basis, check each polynomial under microscopic flavor scaling, and
compute the ordinary linear trace. The result is the symmetric square
character, not the unsymmetrized color trace. -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoFlavorCartanTrace
open Matrix Complex MvPolynomial Module
open D4FluxTwoFlavorPlethysm (Ex PairW op pairs eigenvalue symmetricTrace symmetric_square)
open D4FluxTwoFlavorOperatorSpace (space pull lift equiv)
open D4FluxTwoFlavorColorLaw (val)
open D4FluxTwoFlavorDeterminantPencil (M)
open D4FluxCoincidentFlavorWeights (w)
abbrev S (p:ℕ):Set (Fin 3→₀ℕ):={e|e.degree=p}
instance (p:ℕ):Fintype (Ex p):=Fintype.ofEquiv (PairW p) (pairs p).symm
def incl (p:ℕ):restrictSupport ℂ (S p)≃ₗ[ℂ]homogeneousSubmodule (Fin 3) ℂ p:=
  LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported (Fin 3) ℂ p).symm
def basis (p:ℕ):Basis (Ex p) ℂ (space p):=
  (basisRestrictSupport ℂ (S p)).map ((incl p).trans (equiv p))
theorem vectors (p:ℕ) (e:Ex p):(basis p e).val=op e.val:=by
  rw [basis,Basis.map_apply]
  change pull (((basisRestrictSupport ℂ (S p)) e).val)=pull (monomial e.val 1)
  congr 1
  change (((AddMonoidAlgebra.supportedEquivFinsupp (R:=ℂ) (S:=ℂ) (S p)).symm (Finsupp.single e 1)).val)=_
  apply AddMonoidAlgebra.ext
  change (((Finsupp.supportedEquivFinsupp (R:=ℂ) (S p)).symm (Finsupp.single e 1)).val) = Finsupp.single e.val 1
  exact Finsupp.supportedEquivFinsupp_symm_single _ _ _
def wt (p:ℕ) (r:ℂ) (e:Ex p):ℂ:=w p ((pairs p e).val.1.val) r*w p ((pairs p e).val.2.val) r
def action (p:ℕ) (r:ℂ):space p→ₗ[ℂ]space p:=Matrix.toLin (basis p) (basis p) (diagonal (wt p r))
theorem diagonal_action (p:ℕ) (r:ℂ) (e:Ex p):action p r (basis p e)=wt p r e • basis p e := by
  classical
  rw [action,Matrix.toLin_self];simp [Matrix.diagonal_apply]
theorem evaluation_vector (p:ℕ) {r:ℂ} (nz:r≠0) (e:Ex p) (A B:M):
    val ((action p r) (basis p e)).val A B=val (basis p e).val (r•A) (r⁻¹•B):=by
  rw [diagonal_action]
  change val (wt p r e • (basis p e).val) A B=_
  rw [vectors];simp only [val,MvPolynomial.smul_eq_C_mul,map_mul,eval_C]
  exact (eigenvalue e nz A B).symm
theorem sum_weights (p:ℕ) (r:ℂ):(∑e:Ex p,wt p r e)=symmetricTrace p r := by
  classical
  let f (q:Fin (p+1)×Fin (p+1)):=w p q.1.val r*w p q.2.val r
  calc
    (∑e:Ex p,wt p r e)=∑q:PairW p,f q.val:=(pairs p).sum_comp (fun q:PairW p=>f q.val)
    _=∑q:Fin (p+1)×Fin (p+1),if q.1 ≤ q.2 then f q else 0:=by
      rw [←Finset.sum_filter];symm;apply Finset.sum_subtype;simp
    _=symmetricTrace p r:=by
      rw [Fintype.sum_prod_type];unfold symmetricTrace
      simp_rw [Finset.sum_range];rfl
theorem trace_formula (p:ℕ) {r:ℂ} (nz:r≠0):
    LinearMap.trace ℂ (space p) (action p r)=
      (D4FluxRankTwoGroundCharacter.chi p r^2+D4FluxRankTwoGroundCharacter.chi p (r^2))/2 := by
  rw [action,Matrix.trace_toLin_eq,Matrix.trace_diagonal,sum_weights,symmetric_square p nz]
end AdS4CFT3.D4FluxTwoFlavorCartanTrace
#print axioms AdS4CFT3.D4FluxTwoFlavorCartanTrace.trace_formula
