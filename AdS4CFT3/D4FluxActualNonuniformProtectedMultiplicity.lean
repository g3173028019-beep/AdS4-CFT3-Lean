import AdS4CFT3.D4FluxActualNonuniformFluxCoefficientSpace
import AdS4CFT3.D4FluxActualFluxBlockPatchedOperatorDictionary

/-! # Exact dimension and total conformal grading of all four-flavor flux blocks

At every actual classical holomorphic nonuniform magnetic profile,
the multiplicity of the entire balanced Weyl polynomial space is the
product of the exact symmetric-power dimensions of the individual
blocks. The homogeneous total matter degree is forced by actual
monomial coefficients, not by an independent grading declaration.
With standard positive holomorphic GNO Gauss input p_c=k*m_c and
the protected scalar weight 1/2, this gives Δ=k Σr_c m_c/2, without
counting unproved quantum cohomology. Together with the preceding
patching theorem every state counted has a true relative covariant
function on the simultaneous diagonalizable vacuum orbit. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualNonuniformProtectedMultiplicity
open MvPolynomial
open D4FluxActualIndependentFluxBlockOrbit
open D4FluxActualNonuniformFluxCoefficientSpace (sector Bags coefficientEquiv)
open D4FluxActualMultiflavorGeneratorCount (row_shell_count)
open D4FluxActualVeroneseBraneLetters (degreeKRows)
open D4FluxActualMultiflavorResidualRing (row weight)
open D4FluxActualFluxBlockPatchedOperatorDictionary
variable {b:ℕ} (rank p:Fin b→ℕ)
theorem true_nonuniform_rank:
    Module.finrank ℂ (sector rank p)=
      ∏c:Fin b,(((p c+3).choose 3)+rank c-1).choose (rank c):=by
  classical
  rw [(coefficientEquiv rank p).finrank_eq,Module.finrank_pi_fintype]
  simp only [Module.finrank_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  change Fintype.card (∀c:Fin b,Sym (degreeKRows (p c)) (rank c))=_
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl;intro c _
  rw [Sym.card_sym_eq_choose,row_shell_count]
def degree:ℕ:=∑c:Fin b,rank c*p c
theorem support_degree {F:BlockPoly rank} (H:BlockBalanced rank p F)
    (d:Ex rank) (hd:d∈F.support):d.degree=degree rank p:=by
  rw [Finsupp.degree_eq_sum,Fintype.sum_sigma,degree]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ia:Fin (rank c)×Fin 4,d ⟨c,ia⟩)=_
  rw [Fintype.sum_prod_type]
  have E (i:Fin (rank c)):(∑a:Fin 4,d ⟨c,(i,a)⟩)=p c:=H d hd c i
  simp only [E,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl
theorem global_scaling (F:sector rank p) (z:ℂ) (x:Cartan rank):
    evaluate rank F.val (fun c ia=>z*x c ia)=z^(degree rank p)*evaluate rank F.val x:=by
  classical
  have E (d:Ex rank) (hd:d∈F.val.support):
      evaluate rank (monomial d (F.val.coeff d)) (fun c ia=>z*x c ia)=
        z^(degree rank p)*evaluate rank (monomial d (F.val.coeff d)) x:=by
    simp only [evaluate,eval_monomial]
    rw [Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
    simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    rw [←Finsupp.degree_eq_sum,support_degree rank p F.property.1 d hd]
    ring
  calc
    _=evaluate rank (∑d∈F.val.support,monomial d (F.val.coeff d)) (fun c ia=>z*x c ia):=by
      rw [F.val.support_sum_monomial_coeff]
    _=z^(degree rank p)*evaluate rank (∑d∈F.val.support,monomial d (F.val.coeff d)) x:=by
      unfold evaluate at E ⊢
      rw [map_sum,map_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl E
    _=_:=by rw [F.val.support_sum_monomial_coeff]
theorem physical_GNO_degree (k:ℕ) (m:Fin b→ℕ):
    degree rank (fun c=>k*m c)=k*∑c:Fin b,rank c*m c:=by
  rw [degree,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro c _;ring
theorem complete_physical_nonuniform (k:ℕ) (m:Fin b→ℕ):
    let p:=fun c=>k*m c
    (Module.finrank ℂ (sector rank p)=∏c:Fin b,(((k*m c+3).choose 3)+rank c-1).choose (rank c)) ∧
    (∀F:sector rank p,∃L:Config rank→ℂ,
      (∀x:Cartan rank,L (diagonalConfiguration rank x)=evaluate rank F.val x) ∧
      (∀A:Config rank,vacuum rank A→∀U W:Gauge rank,L (action rank U W A)=character rank p U W*L A)):=by
  dsimp
  refine ⟨true_nonuniform_rank rank _,?_⟩
  intro F
  exact complete_nonuniform_dictionary rank _ F.val F.property.1 F.property.2
end AdS4CFT3.D4FluxActualNonuniformProtectedMultiplicity
#print axioms AdS4CFT3.D4FluxActualNonuniformProtectedMultiplicity.complete_physical_nonuniform
#print axioms AdS4CFT3.D4FluxActualNonuniformProtectedMultiplicity.global_scaling
