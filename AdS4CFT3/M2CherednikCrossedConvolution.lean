import AdS4CFT3.M2CherednikPrincipalCrossedTerm
/-! # Associated principal multiplication on arbitrary finite PBW sums
This extends the individual normal-word rule to the entire polynomial
operator image. The full quantized product minus the classical *crossed*
convolution loses an order. When the first factor has no momentum the
equality is exact, including the whole order-zero subalgebra. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
open M2DunklFinite (relabel)
variable {N:ℕ}

def principalConvolution (A B:Coefficients N):Coefficients N:=
  ∑u∈A.support,∑v∈B.support,Finsupp.single (crossedLabel u v) (A u*relabel u.1 (B v))

def totalDefect (c:ℂ)(A B:Coefficients N):Op N:=
  ∑u∈A.support,∑v∈B.support,crossedDefect c u v (A u) (B v)

theorem actual_convolution_identity (c:ℂ)(A B:Coefficients N):
    normalAction N c A*normalAction N c B=
    normalAction N c (principalConvolution A B)+totalDefect c A B:=by
  rw [action_as_sum c A,action_as_sum c B,Finset.sum_mul]
  simp_rw [Finset.mul_sum,actual_crossed_product,Finset.sum_add_distrib]
  unfold principalConvolution totalDefect;simp only [map_sum,one_label]

theorem convolution_in_zero_order (c:ℂ)(A B:Coefficients N)
    (base:A∈degreeSpace N 0):normalAction N c A*normalAction N c B=
      normalAction N c (principalConvolution A B):=by
  rw [actual_convolution_identity]
  suffices h:totalDefect c A B=0 by rw [h,add_zero]
  apply Finset.sum_eq_zero;intro u hu
  have e:height u.2=0:=Nat.eq_zero_of_le_zero ((within_order 0 A).mp base u hu)
  apply Finset.sum_eq_zero;intro v _
  exact crossed_defect_pure_position c _ _ _ _ e

theorem whole_principal_product (c:ℂ)(A B:Coefficients N){a b:ℕ}
    (left:A∈degreeSpace N a)(right:B∈degreeSpace N b):
    normalAction N c A*normalAction N c B-normalAction N c (principalConvolution A B)
      ∈ofOrder N c (a+b-1):=by
  rw [actual_convolution_identity,add_sub_cancel_left]
  apply (ofOrder N c _).sum_mem;intro u hu
  apply (ofOrder N c _).sum_mem;intro v hv
  have ub:height u.2≤a:=(within_order _ _).mp left u hu
  have vb:height v.2≤b:=(within_order _ _).mp right v hv
  cases e:height u.2 with
  | zero=>rw [crossed_defect_pure_position c _ _ _ _ e];exact (ofOrder N c _).zero_mem
  | succ k=>
    apply order_increases c (show k+height v.2≤a+b-1 by omega)
    exact crossed_defect_loses_order c _ _ _ _ e

/-- Equality of all top-degree coefficients as a statement about the unique
PBW expansion of the product, so cancellations do not affect the conclusion. -/
theorem top_convolution_coefficient (c:ℂ)(A B C:Coefficients N){a b:ℕ}
    (left:A∈degreeSpace N a)(right:B∈degreeSpace N b)
    (actual:normalAction N c C=normalAction N c A*normalAction N c B)
    (u:Label N)(top:a+b-1<height u.2):C u=(principalConvolution A B) u:=by
  have low:=whole_principal_product c A B left right
  rw [←actual,←map_sub] at low
  obtain ⟨L,limit,eq⟩:=low
  rw [faithful_normal_order c eq] at limit
  have x:=limit u top
  exact sub_eq_zero.mp x

#print axioms whole_principal_product
#print axioms top_convolution_coefficient
end AdS4CFT3.M2CherednikPBW
