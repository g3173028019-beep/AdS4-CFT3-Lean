import AdS4CFT3.D4FluxActualSchurGrading
import Mathlib.Data.Fin.Tuple.Sort

/-! # A coefficient chamber for alternating holomorphic polynomials

An alternating polynomial is determined by its strictly increasing
coefficient tuples. A coefficient on any collision face is identically
zero, by the genuine transposition sign. For every regular tuple,
sorting into the unique Weyl chamber fixes that coefficient with its
actual permutation sign. This is the finite-N chamber decomposition
of alternating polynomials, including all coincidence faces. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualAlternatingCoefficientChamber
open MvPolynomial
open D4FluxActualEigenvalueDiagonalFactors (P)
open D4FluxActualDressedAlternantPieri (Profile)
open D4FluxActualSchurQuotient (numerator)
open D4FluxActualSchurGrading (numerator_permutation)
def exponent {N:ℕ} (u:Profile N):Fin N→₀ℕ:=Finsupp.equivFunOnFinite.symm u
@[simp] theorem exponent_entry {N:ℕ} (u:Profile N) (i:Fin N):exponent u i=u i:=rfl
theorem exponent_inverse {N:ℕ} (d:Fin N→₀ℕ):exponent (fun i=>d i)=d:=by
  ext i;rfl
theorem exponent_injective {N:ℕ}:Function.Injective (exponent (N:=N)) :=
  Finsupp.equivFunOnFinite.symm.injective
def signC {N:ℕ} (π:Equiv.Perm (Fin N)):ℂ:=↑↑(Equiv.Perm.sign π)
def Alternating {N:ℕ} (p:P N):Prop:=
  ∀π:Equiv.Perm (Fin N),rename π p=C (signC π)*p
def Symmetric {N:ℕ} (p:P N):Prop:=
  ∀π:Equiv.Perm (Fin N),rename π p=p
theorem exponent_permutation {N:ℕ} (u:Profile N) (π:Equiv.Perm (Fin N)):
    (exponent (u∘π)).mapDomain π=exponent u:=by
  ext i
  obtain ⟨l,rfl⟩:=π.surjective i
  rw [Finsupp.mapDomain_apply_of_injective π.injective]
  rfl
theorem coefficient_covariance {N:ℕ} {p:P N} (h:Alternating p)
    (u:Profile N) (π:Equiv.Perm (Fin N)):
    p.coeff (exponent (u∘π))=signC π*p.coeff (exponent u):=by
  calc
    _=(rename π p).coeff ((exponent (u∘π)).mapDomain π):=
      (coeff_rename_mapDomain π π.injective _ _).symm
    _=_:=by rw [exponent_permutation,h π,coeff_C_mul]
theorem numerator_alternating {N:ℕ} (u:Profile N):Alternating (numerator u):=by
  intro π
  simpa [signC] using numerator_permutation π u
theorem sum_alternating {N:ℕ} {ι:Type*} (s:Finset ι) (f:ι→P N)
    (h:∀i∈s,Alternating (f i)):Alternating (∑i∈s,f i):=by
  intro π
  rw [map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi=>h i hi π)
theorem const_alternating {N:ℕ} {p:P N} (h:Alternating p) (c:ℂ):
    Alternating (C c*p):=by
  intro π
  rw [map_mul,rename_C,h π];ring
theorem coefficient_collision {N:ℕ} {p:P N} (h:Alternating p)
    (u:Profile N) {i j:Fin N} (ne:i≠j) (e:u i=u j):
    p.coeff (exponent u)=0:=by
  have E:u∘Equiv.swap i j=u:=by
    funext l
    change u (Equiv.swap i j l)=u l
    by_cases L:l=i
    · subst l;simp [e]
    · by_cases M:l=j
      · subst l;simp [e]
      · rw [Equiv.swap_apply_of_ne_of_ne L M]
  have H:=coefficient_covariance h u (Equiv.swap i j)
  rw [E] at H
  simp [signC,Equiv.Perm.sign_swap ne] at H
  linear_combination (1/2:ℂ)*H
theorem sorted_increasing {N:ℕ} (u:Profile N) (h:Function.Injective u):
    StrictMono (u∘Tuple.sort u):=by
  have M:=Tuple.monotone_sort u
  intro i j ij
  exact lt_of_le_of_ne (M ij.le) ((h.comp (Tuple.sort u).injective).ne ij.ne)
theorem chamber_ext {N:ℕ} {p q:P N} (hp:Alternating p) (hq:Alternating q)
    (h:∀u:Profile N,StrictMono u→p.coeff (exponent u)=q.coeff (exponent u)):
    p=q:=by
  ext d
  let u:Profile N:=fun i=>d i
  have D:exponent u=d:=exponent_inverse d
  by_cases H:Function.Injective u
  · have e:=h (u∘Tuple.sort u) (sorted_increasing u H)
    rw [coefficient_covariance hp,coefficient_covariance hq,D] at e
    apply mul_left_cancel₀ (a:=signC (Tuple.sort u)) _ e
    exact IsUnit.ne_zero (IsUnit.map (Int.castRingHom ℂ) (Equiv.Perm.sign (Tuple.sort u)).isUnit)
  · simp only [Function.Injective,not_forall] at H
    obtain ⟨i,j,H⟩:=H;push_neg at H
    rw [←D,coefficient_collision hp u H.2 H.1,coefficient_collision hq u H.2 H.1]
end AdS4CFT3.D4FluxActualAlternatingCoefficientChamber
#print axioms AdS4CFT3.D4FluxActualAlternatingCoefficientChamber.chamber_ext
