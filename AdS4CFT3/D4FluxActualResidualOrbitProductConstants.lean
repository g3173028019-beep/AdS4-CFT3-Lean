import AdS4CFT3.D4FluxActualResidualHilbertSpace

/-! # Exact multiplication constants of the genuine orbit-sum basis

For arbitrary finite N, k and actual homogeneous matter degrees,
take the canonical monomial-orbit basis of the true residual
holomorphic phase/Weyl invariant algebra. Its product coefficient
in any output orbit is the number of pairs of genuine allowed
ordered exponent assignments in each input orbit whose actual
Cartesian exponents add to the chosen output exponent. Thus all
multiplication constants are nonnegative integers, independent
of the chosen output representative even on coincident rows.
This is an exact unnormalized classical protected algebra product;
it is not a claim about physical quantum OPE normalization. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualResidualOrbitProductConstants
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualMultiflavorResidualRing (physicalRing)
open D4FluxActualResidualHomogeneousOrbitLabels (Assignment Label label actualExponent)
open D4FluxActualResidualHilbertSpace
variable {N k d e:ℕ} [NeZero k]
def product (F:sector N k d) (G:sector N k e):sector N k (d+e):=
  ⟨F.val*G.val,by
    have hF:F.val∈physicalRing N k ∧ F.val.IsHomogeneous d:=F.property
    have hG:G.val∈physicalRing N k ∧ G.val.IsHomogeneous e:=G.property
    exact ⟨(physicalRing N k).mul_mem hF.1 hG.1,hF.2.mul hG.2⟩⟩
def orbitBasis (s:Label N k d):sector N k d:=
  fromCoeffs (fun t=>if t=s then 1 else 0)
theorem orbit_basis_coefficient (s:Label N k d) (t:Assignment N k d):
    (orbitBasis s).val.coeff (actualExponent t)=if label t=s then 1 else 0:=by
  exact coeff_raw _ t
theorem orbit_basis_output (s t:Label N k d):
    toCoeffs (orbitBasis s) t=if t=s then 1 else 0:=congrFun (to_from _) t
theorem orbit_basis_expansion (s:Label N k d):
    (orbitBasis s).val=∑t:Assignment N k d,if label t=s then monomial (actualExponent t) 1 else 0:=by
  classical
  change raw (fun t=>if t=s then 1 else 0)=_
  rw [raw]
  apply Finset.sum_congr rfl;intro t _
  by_cases H:label t=s <;>simp [H]
abbrev Pair (N k d e:ℕ):=Assignment N k d × Assignment N k e
def compatible (s:Label N k d) (t:Label N k e) (out:ActualExponent N)
    (u:Pair N k d e):Prop:=
  label u.1=s ∧ label u.2=t ∧ actualExponent u.1+actualExponent u.2=out
def count (s:Label N k d) (t:Label N k e) (out:ActualExponent N):ℕ:=by
  classical
  exact ((Finset.univ:Finset (Pair N k d e)).filter (compatible s t out)).card
theorem true_coefficient_count (s:Label N k d) (t:Label N k e) (out:ActualExponent N):
    (product (orbitBasis s) (orbitBasis t)).val.coeff out=(count s t out:ℂ):=by
  classical
  change ((orbitBasis s).val*(orbitBasis t).val).coeff out=_
  rw [orbit_basis_expansion,orbit_basis_expansion,Finset.sum_mul]
  simp_rw [Finset.mul_sum,coeff_sum]
  have E (u:Pair N k d e):
      (((if label u.1=s then monomial (actualExponent u.1) 1 else 0)*
       (if label u.2=t then monomial (actualExponent u.2) 1 else 0):Polys N).coeff out)=
        if compatible s t out u then (1:ℂ) else 0:=by
    by_cases A:label u.1=s
    · by_cases B:label u.2=t
      · simp [A,B,compatible,monomial_mul_monomial,coeff_monomial,eq_comm]
      · simp [A,B,compatible]
    · simp [A,compatible]
  have A:(∑x:Assignment N k d,∑y:Assignment N k e,
      (((if label x=s then monomial (actualExponent x) 1 else 0)*
        (if label y=t then monomial (actualExponent y) 1 else 0):Polys N).coeff out))=
      ∑u:Pair N k d e,if compatible s t out u then (1:ℂ) else 0:=by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl;intro x _
    apply Finset.sum_congr rfl;intro y _
    exact E (x,y)
  rw [A,count,←Finset.sum_filter]
  simp
theorem true_structure_constant (s:Label N k d) (t:Label N k e)
    (r:Label N k (d+e)):
    toCoeffs (product (orbitBasis s) (orbitBasis t)) r=
       (count s t (actualExponent (representative r)):ℂ):=
  true_coefficient_count s t _
theorem independent_output_representative (s:Label N k d) (t:Label N k e)
    (u v:Assignment N k (d+e)) (H:label u=label v):
    count s t (actualExponent u)=count s t (actualExponent v):=by
  have E:=orbit_coeff (product (orbitBasis s) (orbitBasis t)) u v H
  rw [true_coefficient_count,true_coefficient_count] at E
  exact_mod_cast E
theorem all_true_products_nonnegative (s:Label N k d) (t:Label N k e)
    (r:Label N k (d+e)):
    ∃n:ℕ,toCoeffs (product (orbitBasis s) (orbitBasis t)) r=n:=
  ⟨_,true_structure_constant s t r⟩
end AdS4CFT3.D4FluxActualResidualOrbitProductConstants
#print axioms AdS4CFT3.D4FluxActualResidualOrbitProductConstants.true_structure_constant
