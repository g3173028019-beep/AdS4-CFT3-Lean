import AdS4CFT3.D4FluxActualSchurChamberBasis
import AdS4CFT3.D4FluxActualSchurFermiDictionary

/-! # Exact image of level-k holomorphic single-flavor dressing

All effective eigenvalue polynomials embed in the physical Cartan
polynomial ring at k>0. Their image is exactly the polynomials whose
monomial lattice has powers divisible by k in the selected flavor,
and no powers in the remaining three flavors. The inverse uses
coefficient extraction, not a choice of kth roots of Cartan fields.
Weyl invariance in the physical coordinates is precisely invariance
of the uniquely determined effective polynomial. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSingleFlavorDressingImage
open MvPolynomial
open D4FluxActualEigenvalueDiagonalFactors (P)
open D4FluxActualDressedAlternantPieri (Profile Polys w)
open D4FluxActualSchurQuotient (dress)
open D4FluxActualAlternatingCoefficientChamber (exponent exponent_inverse Symmetric)
open D4FluxActualSchurIndependence (exponents exponent_injective dressed_product)
open D4FluxActualSchurChamberBasis (plain_product)
abbrev ActualExponent (N:ℕ):=(Fin N × Fin 4)→₀ℕ
def electric {N:ℕ} (k:ℕ) (a:Fin 4) (d:Fin N→₀ℕ):ActualExponent N:=
  exponents k a (fun i=>d i)
theorem electric_injective {N:ℕ} (k:ℕ) [NeZero k] (a:Fin 4):
    Function.Injective (electric (N:=N) k a):=by
  intro d e H
  have E:=exponent_injective k a H
  ext i;exact congrFun E i
theorem actual_monomial {N:ℕ} (k:ℕ) (a:Fin 4) (d:Fin N→₀ℕ) (c:ℂ):
    dress k a (monomial d c)=monomial (electric k a d) c:=by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
  rw [map_mul,map_prod]
  have A:dress (N:=N) k a (C c)=C c:=by simp [dress]
  rw [A]
  have B (i:Fin N):dress k a (X i ^ d i)=w k a i ^ d i:=by simp [dress]
  simp_rw [B]
  rw [dressed_product,C_mul_monomial,mul_one]
  rfl
theorem actual_coeff {N:ℕ} (k:ℕ) [NeZero k] (a:Fin 4) (p:P N) (d:Fin N→₀ℕ):
    (dress k a p).coeff (electric k a d)=p.coeff d:=by
  classical
  nth_rewrite 1 [←p.support_sum_monomial_coeff]
  simp only [map_sum,actual_monomial,coeff_sum,coeff_monomial,(electric_injective k a).eq_iff]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.mp h).symm
theorem dress_injective {N:ℕ} (k:ℕ) [NeZero k] (a:Fin 4):
    Function.Injective (dress (N:=N) k a):=by
  intro p q e
  ext d
  have H:=congrArg (fun t:Polys N=>t.coeff (electric k a d)) e
  simpa [actual_coeff] using H
def InFlavorLattice {N:ℕ} (k:ℕ) (a:Fin 4) (p:Polys N):Prop:=
  ∀d∈p.support, (∀i:Fin N,k∣d (i,a)) ∧ (∀ i:Fin N,∀b:Fin 4,b≠a→d (i,b)=0)
def magneticExponent {N:ℕ} (k:ℕ) (a:Fin 4) (d:ActualExponent N):Fin N→₀ℕ:=
  exponent (fun i=>d (i,a)/k)
theorem electric_lattice {N:ℕ} (k:ℕ) (a:Fin 4) (d:Fin N→₀ℕ):
    (∀i:Fin N,k∣electric k a d (i,a)) ∧
    (∀i:Fin N,∀b:Fin 4,b≠a→electric k a d (i,b)=0):=by
  constructor
  · intro i
    simp [electric,D4FluxActualSchurIndependence.entry]
  · intro i b H
    simp [electric,D4FluxActualSchurIndependence.entry,Ne.symm H]
theorem reconstruct_electric {N:ℕ} (k:ℕ) (a:Fin 4) (d:ActualExponent N)
    (h:(∀i:Fin N,k∣d (i,a)) ∧ (∀ i:Fin N,∀b:Fin 4,b≠a→d (i,b)=0)):
    electric k a (magneticExponent k a d)=d:=by
  ext ia
  rcases ia with ⟨i,b⟩
  simp only [electric,D4FluxActualSchurIndependence.entry,magneticExponent,
    D4FluxActualAlternatingCoefficientChamber.exponent_entry]
  by_cases H:a=b
  · subst b;simp only [ite_true]
    exact Nat.mul_div_cancel' (h.1 i)
  · simp [H,h.2 i b (Ne.symm H)]
def undress {N:ℕ} (k:ℕ) (a:Fin 4) (p:Polys N):P N:=
  ∑d∈p.support,monomial (magneticExponent k a d) (p.coeff d)
theorem dress_undress {N:ℕ} (k:ℕ) (a:Fin 4) {p:Polys N}
    (hp:InFlavorLattice k a p):dress k a (undress k a p)=p:=by
  rw [undress,map_sum]
  simp_rw [actual_monomial]
  calc
    _=∑d∈p.support,monomial d (p.coeff d):=by
      apply Finset.sum_congr rfl;intro d hd
      rw [reconstruct_electric k a d (hp d hd)]
    _=p:=p.support_sum_monomial_coeff
theorem dress_in_lattice {N:ℕ} (k:ℕ) (a:Fin 4) (p:P N):
    InFlavorLattice k a (dress k a p):=by
  classical
  intro d hd
  have H:∃u∈p.support,electric k a u=d:=by
    by_contra! H
    rw [←p.support_sum_monomial_coeff,map_sum] at hd
    rw [mem_support_iff,coeff_sum] at hd
    apply hd
    apply Finset.sum_eq_zero;intro u hu
    rw [actual_monomial,coeff_monomial,if_neg (Ne.symm (H u hu))]
  obtain ⟨u,_,rfl⟩:=H
  exact electric_lattice k a u
theorem exact_image {N:ℕ} (k:ℕ) [NeZero k] (a:Fin 4) (p:Polys N):
    InFlavorLattice k a p ↔ ∃!q:P N,dress k a q=p:=by
  constructor
  · intro H
    refine ⟨undress k a p,dress_undress k a H,?_⟩
    intro q h
    exact dress_injective k a (h.trans (dress_undress k a H).symm)
  · rintro ⟨q,rfl,_⟩
    exact dress_in_lattice k a q
def permuteSlots {N:ℕ} (π:Equiv.Perm (Fin N)) (ia:Fin N × Fin 4):Fin N × Fin 4:=
  (π ia.1,ia.2)
theorem dress_permute {N:ℕ} (k:ℕ) (a:Fin 4) (π:Equiv.Perm (Fin N)) (p:P N):
    dress k a (rename π p)=rename (permuteSlots π) (dress k a p):=by
  have E:(dress k a).comp (rename π)=(rename (permuteSlots π)).comp (dress k a):=by
    apply MvPolynomial.algHom_ext;intro i
    simp [dress,w,permuteSlots]
  exact DFunLike.congr_fun E p
theorem symmetry_of_dressed {N:ℕ} (k:ℕ) [NeZero k] (a:Fin 4) (p:P N):
    Symmetric p ↔ ∀π:Equiv.Perm (Fin N),
      rename (permuteSlots π) (dress k a p)=dress k a p:=by
  constructor
  · intro H π;rw [←dress_permute,H π]
  · intro H π
    apply dress_injective k a
    rw [dress_permute,H π]
end AdS4CFT3.D4FluxActualSingleFlavorDressingImage
#print axioms AdS4CFT3.D4FluxActualSingleFlavorDressingImage.exact_image
#print axioms AdS4CFT3.D4FluxActualSingleFlavorDressingImage.symmetry_of_dressed
