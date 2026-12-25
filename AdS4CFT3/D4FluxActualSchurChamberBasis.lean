import AdS4CFT3.D4FluxActualAlternatingCoefficientChamber
import AdS4CFT3.D4FluxActualSchurIndependence

/-! # Exact finite-N expansion of symmetric holomorphic polynomials

The coefficients of the full alternating polynomial are reconstructed
from its increasing exponent tuples. Multiplication by the filled-sea
Vandermonde sends a symmetric polynomial into this alternating
subspace. Cancelling the nonzero Vandermonde then yields the actual
finite Schur expansion. The coefficient set is a finite subset of the
support of the polynomial times the sea; no formal character expansion
or asymptotic rank argument is used. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSchurChamberBasis
open MvPolynomial Matrix
open D4FluxActualEigenvalueDiagonalFactors (P)
open D4FluxActualDressedAlternantPieri (Profile)
open D4FluxActualSchurQuotient
open D4FluxActualSchurGrading (numerator_permutation numerator_degree)
open D4FluxActualAlternatingCoefficientChamber
open D4FluxActualSchurIndependence (increasing_unique)
theorem plain_product {N:ℕ} (u:Profile N):
    (∏i:Fin N,(X i:P N)^u i)=monomial (exponent u) 1:=by
  rw [monomial_eq,C_1,one_mul,Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
  rfl
theorem numerator_expansion {N:ℕ} (u:Profile N):
    numerator u=∑π:Equiv.Perm (Fin N),monomial (exponent (u∘π)) (signC π):=by
  classical
  simp only [numerator,Matrix.det_apply',Matrix.of_apply]
  apply Finset.sum_congr rfl;intro π _
  change (↑↑(Equiv.Perm.sign π):P N)*(∏i:Fin N,X i^(u∘π) i)=_
  rw [plain_product,show ((Equiv.Perm.sign π:ℤ):P N)=C (signC π) by simp [signC],
    C_mul_monomial,mul_one]
theorem regular_coefficient {N:ℕ} (u v:Profile N) (hu:StrictMono u) (hv:StrictMono v):
    (numerator v).coeff (exponent u)=if u=v then 1 else 0:=by
  classical
  rw [numerator_expansion,coeff_sum]
  by_cases E:u=v
  · subst v
    rw [if_pos rfl,Finset.sum_eq_single (1:Equiv.Perm (Fin N))]
    · simp [signC,coeff_monomial]
    · intro π _ hn
      rw [coeff_monomial,if_neg]
      intro H
      have T:=exponent_injective H
      exact hn (increasing_unique ⟨u,hu⟩ ⟨u,hu⟩ π T.symm).2
    · simp
  · rw [if_neg E]
    apply Finset.sum_eq_zero;intro π _
    rw [coeff_monomial,if_neg]
    intro H
    have T:=exponent_injective H
    exact E (congrArg Subtype.val (increasing_unique ⟨u,hu⟩ ⟨v,hv⟩ π T.symm).1).symm
def chamber {N:ℕ} (p:P N):Finset (Fin N→₀ℕ):=
  p.support.filter (fun d=>StrictMono (fun i=>d i))
theorem mem_chamber {N:ℕ} {p:P N} {d:Fin N→₀ℕ}:
    d∈chamber p ↔ p.coeff d≠0 ∧ StrictMono (fun i=>d i):=by
  simp [chamber,MvPolynomial.mem_support_iff]
theorem chamber_expansion {N:ℕ} (p:P N) (hp:Alternating p):
    p=∑d∈chamber p,C (p.coeff d)*numerator (fun i=>d i):=by
  classical
  apply chamber_ext hp
    (sum_alternating _ _ (fun d _=>const_alternating (numerator_alternating _) _))
  intro u hu
  rw [coeff_sum]
  have E (d:Fin N→₀ℕ) (hd:d∈chamber p):
      (C (p.coeff d)*numerator (fun i=>d i)).coeff (exponent u)=
        if exponent u=d then p.coeff d else 0:=by
    rw [coeff_C_mul,regular_coefficient u _ hu (mem_chamber.mp hd).2]
    have H:u=(fun i=>d i) ↔ exponent u=d:=by
      constructor
      · rintro rfl;exact exponent_inverse d
      · intro h;funext i;exact congrArg (fun x:Fin N→₀ℕ=>x i) h
    simp [H,mul_ite]
  by_cases H:exponent u∈chamber p
  · rw [Finset.sum_congr rfl E,Finset.sum_ite_eq,if_pos H]
  · have Z:p.coeff (exponent u)=0:=by
      by_contra nz
      apply H;exact mem_chamber.mpr ⟨nz,hu⟩
    rw [Finset.sum_congr rfl E,Finset.sum_ite_eq,if_neg H,Z]
theorem sea_times_alternating {N:ℕ} {p:P N} (hp:Symmetric p):
    Alternating (sea N*p):=by
  intro π
  change rename π (numerator (fun i:Fin N=>i.val)*p)=_
  rw [map_mul,numerator_permutation,hp π,mul_assoc]
  simp [signC,sea]
theorem global_schur_expansion {N:ℕ} (p:P N) (hp:Symmetric p):
    p=∑d∈chamber (sea N*p),C ((sea N*p).coeff d)*schur (fun i=>d i):=by
  apply mul_left_cancel₀ (sea_ne N)
  rw [Finset.mul_sum]
  have E (d:Fin N→₀ℕ):
      sea N*(C ((sea N*p).coeff d)*schur (fun i=>d i))=
      C ((sea N*p).coeff d)*numerator (fun i=>d i):=by
    rw [←mul_assoc,mul_comm (sea N),mul_assoc,bialternant]
  simp_rw [E]
  exact chamber_expansion _ (sea_times_alternating hp)
theorem symmetric_chamber_degree {N l:ℕ} {p:P N} (hp:p.IsHomogeneous l)
    {d:Fin N→₀ℕ} (hd:d∈chamber (sea N*p)):
    d.degree=(∑i:Fin N,i.val)+l:=by
  have H:(sea N*p).IsHomogeneous ((∑i:Fin N,i.val)+l):=
    (numerator_degree (fun i:Fin N=>i.val)).mul hp
  have E:=H ((mem_chamber.mp hd).1)
  simpa [Finsupp.degree_eq_weight_one,Pi.one_def] using E
/-- The physically dressed pullback of any symmetric effective
    polynomial is an explicit finite sum of actual dressed Schurs. -/
theorem actual_spanning {N:ℕ} (k:ℕ) (a:Fin 4) (p:P N) (hp:Symmetric p):
    dress k a p=∑d∈chamber (sea N*p),C ((sea N*p).coeff d)*dressedSchur k a (fun i=>d i):=by
  have H:=congrArg (dress k a) (global_schur_expansion p hp)
  simpa [map_sum,map_mul,dress,dressedSchur] using H
end AdS4CFT3.D4FluxActualSchurChamberBasis
#print axioms AdS4CFT3.D4FluxActualSchurChamberBasis.global_schur_expansion
#print axioms AdS4CFT3.D4FluxActualSchurChamberBasis.actual_spanning
