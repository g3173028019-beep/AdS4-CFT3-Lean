import AdS4CFT3.M2CherednikCrossedConvolution
import AdS4CFT3.M2CherednikDiagonalGeometry
/-! # The classical product on the whole finite-rank spherical associated graded
Summing over the actual terminal permutations and using simultaneous
color invariance converts the labelled crossed convolution to literal
multiplication of phase-space polynomials. For normalized spherical
operators the leading coefficient is exactly one, not N!. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
open M2DunklFinite (relabel)
variable {N:ℕ}

def uniformAdd (N:ℕ):Phase N→+Coefficients N where
  toFun:=uniform
  map_zero':=by apply Finsupp.ext;intro u;rfl
  map_add' f q:=by apply Finsupp.ext;intro u;rfl

theorem uniform_sum {I:Type*}(s:Finset I)(P:I→Phase N):uniform (∑i∈s,P i)=∑i∈s,uniform (P i):=
  map_sum (uniformAdd N) _ _

theorem uniform_monomial (b:Exponent N)(f:State N):
    uniform (monomial b f)=∑g:Group N,Finsupp.single (g,b) f:=by
  apply Finsupp.ext;rintro ⟨h,d⟩
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single h]
  · change (monomial b f).coeff d=_
    by_cases e:b=d <;>simp [MvPolynomial.coeff_monomial,Finsupp.single_apply,e,Ne.symm]
  · intro g _ ne;apply Finsupp.single_eq_of_ne
    intro eq;exact ne (congrArg Prod.fst eq).symm
  · simp

theorem all_relabelled_monomials (g:Group N)(Q:Phase N):diagonal g Q=
    ∑d∈Q.support,monomial (transported g d) (relabel g (Q.coeff d)):=by
  calc diagonal g Q=diagonal g (∑d∈Q.support,monomial d (Q.coeff d)):=congrArg _ (MvPolynomial.as_sum Q)
       _=_:=by
         unfold diagonal;simp only [map_sum,MvPolynomial.map_monomial,MvPolynomial.rename_monomial]
         apply Finset.sum_congr rfl;intro b _
         rw [transport_is_rename];change _=monomial (Finsupp.equivMapDomain g b) _
         rw [Finsupp.equivMapDomain_eq_mapDomain];rfl

def crossEntry (u:Label N)(f:State N)(B:Coefficients N):Coefficients N:=
  ∑v∈B.support,Finsupp.single (crossedLabel u v) (f*relabel u.1 (B v))

theorem crossed_entry_on_polynomial (u:Label N)(f:State N)(Q:Phase N):
    crossEntry u f (uniform Q)=uniform (monomial u.2 f*diagonal u.1 Q):=by
  change (∑v∈(univ:Finset (Group N)) ×ˢ Q.support,
    Finsupp.single (u.1*v.1,u.2+transported u.1 v.2) (f*relabel u.1 (Q.coeff v.2)))=_
  rw [Finset.sum_product,Finset.sum_comm]
  rw [all_relabelled_monomials,Finset.mul_sum,uniform_sum]
  apply Finset.sum_congr rfl;intro d _
  rw [MvPolynomial.monomial_mul_monomial,uniform_monomial]
  exact Equiv.sum_comp (Equiv.mulLeft u.1) (fun g:Group N=>
    Finsupp.single (g,u.2+transported u.1 d) (f*relabel u.1 (Q.coeff d)))

theorem classical_sphere_multiplication (P Q:Phase N)(inv:phaseInvariant Q):
    principalConvolution (uniform P) (uniform Q)=Fintype.card (Group N) • uniform (P*Q):=by
  change (∑u∈(univ:Finset (Group N)) ×ˢ P.support,
    crossEntry u (P.coeff u.2) (uniform Q))=_
  rw [Finset.sum_product]
  have per(g:Group N):(∑u∈P.support,crossEntry (g,u) (P.coeff u) (uniform Q))=uniform (P*Q):=by
    simp_rw [crossed_entry_on_polynomial]
    rw [(invariant_iff_polynomial_fixed Q).mp inv g,←uniform_sum,←Finset.sum_mul,MvPolynomial.support_sum_monomial_coeff]
  simp_rw [per];rw [Finset.sum_const,Finset.card_univ]

def normalizeQuantize (c:ℂ)(P:Phase N):Op N:=
  (Fintype.card (Group N):ℂ)⁻¹ • phaseQuantize c P

def momentumBound (P:Phase N)(a:ℕ):Prop:=∀b∈P.support,height b≤a

theorem order_of_uniform (P:Phase N)(a:ℕ)(h:momentumBound P a):uniform P∈degreeSpace N a:=by
  apply (within_order _ _).mpr;intro u hu
  exact h u.2 (Finset.mem_product.mp hu).2

theorem unnormalized_product_mod_lower (c:ℂ)(P Q:Phase N)
    {a b:ℕ}(pa:momentumBound P a)(qb:momentumBound Q b)(inv:phaseInvariant Q):
    phaseQuantize c P*phaseQuantize c Q-Fintype.card (Group N) • phaseQuantize c (P*Q)
      ∈ofOrder N c (a+b-1):=by
  have ho:=whole_principal_product c (uniform P) (uniform Q)
    (order_of_uniform P a pa) (order_of_uniform Q b qb)
  rwa [classical_sphere_multiplication P Q inv,map_nsmul] at ho

theorem true_spherical_principal_product (c:ℂ)(P Q:Phase N){a b:ℕ}
    (pa:momentumBound P a)(qb:momentumBound Q b)(inv:phaseInvariant Q):
    normalizeQuantize c P*normalizeQuantize c Q-normalizeQuantize c (P*Q)
      ∈ofOrder N c (a+b-1):=by
  have h:=unnormalized_product_mod_lower c P Q pa qb inv
  let z:ℂ:=(Fintype.card (Group N):ℂ)
  have nz:z≠0:=M2DunklFinite.cardinal_unit
  have hh:=(ofOrder N c (a+b-1)).smul_mem (z⁻¹*z⁻¹) h
  rw [smul_sub,←Nat.cast_smul_eq_nsmul ℂ,smul_smul] at hh
  have e:(z⁻¹*z⁻¹)*(Fintype.card (Group N):ℂ)=z⁻¹:=by
    change (z⁻¹*z⁻¹)*z=z⁻¹;field_simp
  rw [e] at hh
  unfold normalizeQuantize;rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  exact hh

#print axioms classical_sphere_multiplication
#print axioms true_spherical_principal_product
end AdS4CFT3.M2CherednikPBW
