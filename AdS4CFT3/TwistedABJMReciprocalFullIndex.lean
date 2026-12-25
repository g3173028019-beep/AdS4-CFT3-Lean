import AdS4CFT3.TwistedABJMReciprocalFlavorSpectrum
import AdS4CFT3.TwistedABJMCompactMaximalFixedIndex
/-! # Finite, explicitly enumerated *whole* reciprocal-flavor Bethe sum
The origin of the k^(4N) factor is the true original Jacobian on each
of the regular Bethe solutions, not a reduced neutral determinant:
all 2N eigenvalues of the logarithmic Jacobian are k. We cancel the
Cartan monomial explicitly, keeping the vector-Weyl factor and the
original genus-three half-holonomy sign (−1)^(N²). No assertion that
the principal logarithmic branch of black-hole chemical potentials lies
on this reciprocal-pair torus; the archived lift convention is fixed. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex Matrix
variable {N k:ℕ}{ω:ℂ}

theorem reciprocal_jacobian_is_scalar {a b:ℂ}(na:a≠0)(nb:b≠0)(τ:ℂ)(x y:Fin N→ℂ)
    (R:∀i j,regular (reciprocalFlavor a b) (y j/x i))(S:solutions k τ (reciprocalFlavor a b) x y):
    originalJacobian k τ (reciprocalFlavor a b) x y=Matrix.diagonal (fun _:Fin N⊕Fin N=>(k:ℂ)):=by
  rw [original_on_solutions S]
  have zero(i j):tangentEdge (reciprocalFlavor a b) (y j/x i)=0:=no_tangent_force_reciprocal a b na nb (R i j)
  ext i j;rcases i with i|i <;>rcases j with j|j
  all_goals simp [originalLogJacobian,edgeJacobian,zero,Matrix.diagonal_apply]

theorem full_reciprocal_jacobian {a b:ℂ}(na:a≠0)(nb:b≠0)(τ:ℂ)(x y:Fin N→ℂ)
    (R:∀i j,regular (reciprocalFlavor a b) (y j/x i))(S:solutions k τ (reciprocalFlavor a b) x y):
    (originalJacobian k τ (reciprocalFlavor a b) x y).det=(k:ℂ)^(2*N):=by
  rw [reciprocal_jacobian_is_scalar na nb τ x y R S,Matrix.det_diagonal]
  simp only [prod_const,card_univ,Fintype.card_sum,Fintype.card_fin,two_mul]

theorem unlabelled_cartan_product (x y:Fin N→ℂ):
    (∏i:Fin N,∏j:Fin N,x i*y j)=cartanWeight x y:=by
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,cartanWeight,mul_pow,prod_mul_distrib,
    ←Finset.prod_pow]

def relativeQuartetProduct (Y:Flavors)(x y:Fin N→ℂ):ℂ:=∏i:Fin N,∏j:Fin N,relativeMatter Y (y j/x i)

theorem full_cartan_cancellation (Y:Flavors)(x y:Fin N→ℂ)(nx:∀i,x i≠0)(ny:∀i,y i≠0):
    chiralNumerator Y x y=cartanWeight x y^2*relativeQuartetProduct Y x y:=by
  have e(i j):fourChirals Y (x i) (y j)=(x i*y j)^2*relativeMatter Y (y j/x i):=by
    rw [mul_comm];apply (div_eq_iff (pow_ne_zero 2 (mul_ne_zero (nx i) (ny j)))).mp
    exact regular_relative_denominator Y (x i) (y j) (nx i) (ny j)
  calc
    _=(∏i:Fin N,∏j:Fin N,(x i*y j)^2)*relativeQuartetProduct Y x y:=by
      simp only [chiralNumerator,e,prod_mul_distrib,relativeQuartetProduct]
    _=_:=by simp only [Finset.prod_pow,unlabelled_cartan_product]

def occupationWeight (k:ℕ)(Y:Flavors)(x y:Fin N→ℂ):ℂ:=
  (-1:ℂ)^(N^2)*(k:ℂ)^(4*N)*relativeQuartetProduct Y x y/(vectorWeyl x*vectorWeyl y)^2

theorem exact_occupied_weight {a b:ℂ}(na:a≠0)(nb:b≠0)(τ:ℂ)(x y:Fin N→ℂ)
    (nx:∀i,x i≠0)(ny:∀i,y i≠0)(R:∀i j,regular (reciprocalFlavor a b) (y j/x i))
    (S:solutions k τ (reciprocalFlavor a b) x y):
    handleElement k τ (reciprocalFlavor a b) x y=occupationWeight k (reciprocalFlavor a b) x y:=by
  have nz:cartanWeight x y≠0:=prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (mul_ne_zero (nx i) (ny i)))
  rw [handleElement,full_reciprocal_jacobian na nb τ x y R S,full_cartan_cancellation _ x y nx ny,
    Fintype.card_fin,fullDenominator,occupationWeight,mul_pow,←pow_mul,show 2*N*2=4*N by omega]
  by_cases z:vectorWeyl x*vectorWeyl y=0
  · simp [z]
  · field_simp [nz,z] <;>ring

def labelledOccupation {N k:ℕ}{τ a b:ℂ}(P:EqualReduced N k τ (reciprocalFlavor a b)):ℂ:=
  physicalUnorderedHandle k τ (reciprocalFlavor a b) P.val.val.1 P.val.val.2 P.property.1 P.property.2

theorem listed_weight_without_Bethe_jacobian {a b τ:ℂ}(na:a≠0)(nb:b≠0)
    (P:EqualReduced N k τ (reciprocalFlavor a b)):
    labelledOccupation P=occupationWeight k (reciprocalFlavor a b)
      (sortedSpectrum P.val.val.1 P.property.1) (sortedSpectrum P.val.val.2 P.property.2):=by
  apply exact_occupied_weight na nb τ
  · intro i;exact P.val.property.1.1 _ (sorted_in _ _ i)
  · intro i;exact P.val.property.1.2 _ (sorted_in _ _ i)
  · intro i j;exact P.val.property.2.2 _ (sorted_in _ _ i) _ (sorted_in _ _ j)
  · exact sorted_solution _ _ P.val.property.2.1

/-- Enumerate the genuine equal-rank Weyl vacua using the two occupation
sets. The term at Q can be computed using only the root lists. -/
def fullPairedSum (w:IsPrimitiveRoot ω k)(hk:0<k)(N:ℕ){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k):ℂ:=
  ∑Q:↥(twoRootLists ω k hk N τ),labelledOccupation ((occupationEquiv w hk N na nb nt A B).symm Q)

theorem all_occupations_exact_weights (w:IsPrimitiveRoot ω k)(hk:0<k)(N:ℕ){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k):
    fullPairedSum w hk N na nb nt A B=
      ∑Q:↥(twoRootLists ω k hk N τ),occupationWeight k (reciprocalFlavor a b)
        (sortedSpectrum Q.val.1 ((mem_powersetCard.mp (mem_product.mp Q.property).1).2))
        (sortedSpectrum Q.val.2 ((mem_powersetCard.mp (mem_product.mp Q.property).2).2)):=by
  unfold fullPairedSum;apply sum_congr rfl;intro Q _
  exact listed_weight_without_Bethe_jacobian na nb ((occupationEquiv w hk N na nb nt A B).symm Q)

#print axioms full_reciprocal_jacobian
#print axioms all_occupations_exact_weights
end AdS4CFT3.Twisted.CyclicSector
