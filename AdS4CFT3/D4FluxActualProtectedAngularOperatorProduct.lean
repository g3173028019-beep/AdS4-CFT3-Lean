import AdS4CFT3.D4FluxActualProtectedAngularCollectionBridge
import AdS4CFT3.D4FluxActualResidualOrbitProductConstants

/-! # Actual finite-N classical protected multiplication in angular labels

Each collection of genuine physical highest-Hopf harmonic
basis labels corresponds to a unique actual invariant
orbit polynomial. Reindexing the complete physical coefficient
map by that bijection gives the genuine finite-N protected
operator basis. Multiplication adds the total matter grade
and has the exact nonnegative integer orbit assignment
structure constant, already proved from polynomial
multiplication. This links classical protected ring products
to the actual angular KK collections without asserting
a bulk-interacting quantum OPE or normalization. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualProtectedAngularOperatorProduct
open D4FluxActualProtectedAngularCollectionBridge (AngularCollection actual_angular_collection_labels)
open D4FluxActualResidualHomogeneousOrbitLabels (Label actualExponent)
open D4FluxActualResidualHilbertSpace (sector toCoeffs fromCoeffs to_from from_to representative)
open D4FluxActualResidualOrbitProductConstants (product orbitBasis orbit_basis_output count true_coefficient_count)
open D4FluxActualMultiflavorResidualRing (physicalRing)
variable {N k A B:ℕ} [NeZero k]
def labelOf (s:AngularCollection k A N):Label N k (k*A):=
  (actual_angular_collection_labels k A N).symm s
def angularOperator (s:AngularCollection k A N):sector N k (k*A):=orbitBasis (labelOf s)
def angularCoeff (F:sector N k (k*A)) (s:AngularCollection k A N):ℂ:=toCoeffs F (labelOf s)
def fromAngularCoeffs (v:AngularCollection k A N→ℂ):sector N k (k*A):=
  fromCoeffs (fun q=>v (actual_angular_collection_labels k A N q))
theorem coeff_operator (s t:AngularCollection k A N):
    angularCoeff (angularOperator s) t=if t=s then 1 else 0:=by
  classical
  rw [angularCoeff,angularOperator,orbit_basis_output]
  have E:labelOf t=labelOf s↔t=s:=(actual_angular_collection_labels k A N).symm.injective.eq_iff
  simp [E]
theorem coeff_reconstruction (v:AngularCollection k A N→ℂ):
    angularCoeff (fromAngularCoeffs v)=v:=by
  funext s
  unfold angularCoeff fromAngularCoeffs labelOf
  rw [to_from,Equiv.apply_symm_apply]
theorem full_reconstruction (F:sector N k (k*A)):
    fromAngularCoeffs (angularCoeff F)=F:=by
  unfold fromAngularCoeffs angularCoeff labelOf
  simp_rw [Equiv.symm_apply_apply]
  exact from_to F
def angularProduct (F:sector N k (k*A)) (G:sector N k (k*B)):sector N k (k*(A+B)):=
  ⟨F.val*G.val,by
    have E:(product F G).val∈physicalRing N k ∧ (product F G).val.IsHomogeneous (k*A+k*B):=
      (product F G).property
    change F.val*G.val∈physicalRing N k ∧ (F.val*G.val).IsHomogeneous (k*(A+B))
    change F.val*G.val∈physicalRing N k ∧ (F.val*G.val).IsHomogeneous (k*A+k*B) at E
    simpa only [Nat.mul_add] using E⟩
theorem actual_angular_product_count (s:AngularCollection k A N) (t:AngularCollection k B N)
    (u:AngularCollection k (A+B) N):
    angularCoeff (angularProduct (angularOperator s) (angularOperator t)) u=
      (count (labelOf s) (labelOf t) (actualExponent (representative (labelOf u))):ℂ):=by
  unfold angularCoeff angularProduct angularOperator
  exact true_coefficient_count (labelOf s) (labelOf t) _
theorem actual_product_nonnegative (s:AngularCollection k A N) (t:AngularCollection k B N)
    (u:AngularCollection k (A+B) N):
    ∃c:ℕ,angularCoeff (angularProduct (angularOperator s) (angularOperator t)) u=(c:ℂ):=
  ⟨_,actual_angular_product_count s t u⟩
end AdS4CFT3.D4FluxActualProtectedAngularOperatorProduct
#print axioms AdS4CFT3.D4FluxActualProtectedAngularOperatorProduct.actual_angular_product_count
#print axioms AdS4CFT3.D4FluxActualProtectedAngularOperatorProduct.full_reconstruction
