import AdS4CFT3.D4FluxRaritaActualEulerHomogeneity
import AdS4CFT3.D4FluxRaritaActualChiralParity
import AdS4CFT3.D4FluxRaritaChiralKernelRank
import Mathlib.Data.Sym.Card

/-! # Finite homogeneous chiral polynomial shells in the actual Fock basis

The grade and chirality restrictions are represented by exactly eight
semispinor coefficient arrays indexed by all monomials of total
degree d in eight coordinates. The coefficient evaluation and finite
tabulation maps are inverse linear maps, hence the shell rank is
8*choose(d+7,7). This is the shell of the same actual polynomial
operators used in the Fischer and transverse field theorems. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaActualShellRank
open D4FluxRaritaActualPolynomialOps
open D4FluxRaritaActualEulerHomogeneity (Ex actual_hom_iff)
open D4FluxRaritaActualChiralParity (grading actual_chiral_iff)
open D4FluxRaritaPolynomialKernelRank (grade grade_mem)
open D4FluxRaritaChiralKernelRank (parity parity_mem)
open D4FluxRaritaPolynomialGrades (hom)
open D4FluxRaritaPolynomialChirality (chiral)
open D4FluxEightCliffordChiralRealization (Ket)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial
abbrev Deg (d:ℕ):={e:Ex // e.degree=d}
instance (d:ℕ):Fintype (Deg d):=Fintype.ofEquiv (Sym Axis d) (Sym.equivNatSum Axis d)
def shell (d:ℕ) (b:Bool):Submodule ℂ F:=grade actual (d:ℂ) ⊓ parity grading b
theorem shell_mem (d:ℕ) (b:Bool) (f:F):f∈shell d b ↔
    hom actual (d:ℂ) f ∧chiral grading b f:=by
  change (f∈grade actual (d:ℂ) ∧f∈parity grading b) ↔_
  rw [grade_mem,parity_mem]
def build (d:ℕ) (b:Bool) (u:Ket→Deg d→ℂ):F:=
  fun c s=>if c=b then ∑e:Deg d,monomial e.1 (u s e) else 0
theorem build_hom (d:ℕ) (b:Bool) (u:Ket→Deg d→ℂ):hom actual (d:ℂ) (build d b u):=by
  apply (actual_hom_iff _ _).mpr
  intro c s
  by_cases H:c=b
  · simp only [build,H,if_true]
    apply IsHomogeneous.sum
    intro e _
    apply isHomogeneous_monomial
    exact e.2
  · simp [build,H,isHomogeneous_zero]
theorem build_chiral (d:ℕ) (b:Bool) (u:Ket→Deg d→ℂ):chiral grading b (build d b u):=by
  apply (actual_chiral_iff _ _).mpr
  intro c H s;simp [build,H]
theorem build_coeff (d:ℕ) (b:Bool) (u:Ket→Deg d→ℂ) (s:Ket) (e:Deg d):
    (build d b u b s).coeff e.1=u s e:=by
  classical
  simp only [build,if_pos rfl,if_true]
  rw [MvPolynomial.coeff_sum,Finset.sum_eq_single e]
  · simp
  · intro j _ h
    rw [coeff_monomial,if_neg]
    intro eq;apply h;apply Subtype.ext;simpa [eq_comm] using eq
  · simp
def coordinates (d:ℕ) (b:Bool):shell d b≃ₗ[ℂ](Ket→Deg d→ℂ) where
  toFun f s e:=(f.1 b s).coeff e.1
  invFun u:=⟨build d b u,(shell_mem d b _).mpr ⟨build_hom d b u,build_chiral d b u⟩⟩
  left_inv f:=by
    apply Subtype.ext
    funext c s
    have H:=(shell_mem d b _).mp f.2
    change build d b (fun s e=>(f.1 b s).coeff e.1) c s=f.1 c s
    by_cases hc:c=b
    · subst c
      ext e
      by_cases he:e.degree=d
      · exact build_coeff d b _ s ⟨e,he⟩
      · have A:((build d b (fun s e=>(f.1 b s).coeff e.1)) b s).IsHomogeneous d:=
          (actual_hom_iff _ _).mp (build_hom d b _) b s
        have B:(f.1 b s).IsHomogeneous d:=(actual_hom_iff _ _).mp H.1 b s
        rw [A.coeff_eq_zero he,B.coeff_eq_zero he]
    · rw [show build d b _ c s=0 by simp [build,hc],
        (actual_chiral_iff _ _).mp H.2 c hc s]
  right_inv u:=by funext s e;exact build_coeff d b u s e
  map_add' f g:=by
    funext s e
    change (f.1 b s+g.1 b s).coeff e.1=_
    simp [MvPolynomial.coeff_add]
  map_smul' r f:=by
    funext s e
    change (r • f.1 b s).coeff e.1=_
    simp [MvPolynomial.coeff_smul,smul_eq_mul]
instance (d:ℕ) (b:Bool):Module.Finite ℂ (shell d b):=Module.Finite.equiv (coordinates d b).symm
theorem deg_card (d:ℕ):Fintype.card (Deg d)=(d+7).choose 7:=by
  let E:Sym Axis d≃Deg d:=Sym.equivNatSum Axis d
  rw [←Fintype.card_congr E,Sym.card_sym_eq_choose,show Fintype.card Axis=8 by decide,
    show 8+d-1=d+7 by omega]
  simpa using (Nat.choose_symm (n:=d+7) (k:=d) (by omega)).symm
theorem dimension (d:ℕ) (b:Bool):Module.finrank ℂ (shell d b)=8*(d+7).choose 7:=by
  rw [(coordinates d b).finrank_eq,Module.finrank_pi_fintype]
  simp [Module.finrank_fintype_fun_eq_card,deg_card,Ket]
end AdS4CFT3.D4FluxRaritaActualShellRank
#print axioms AdS4CFT3.D4FluxRaritaActualShellRank.dimension
