import AdS4CFT3.TwistedABJMQuotientDeterminantPolynomial
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import AdS4CFT3.TwistedABJMSimpleChiralRepeatedRowsGeneral
/-! # Exact resultant tests for physical matter regularity and Weyl collisions

The physical denominator/numerator are nonzero exactly
when four fixed-degree resultants between the actual
two monic characteristics and the linearly scaled
opposite characteristic are nonzero. The nonvanishing
of the constant coefficients enforces nonzero Cartan
coordinates. These tests remain valid when one or both
gauge spectra have any repeated roots. A separate
characteristic/derivative resultant vanishes exactly on
the same-node Weyl discriminant. Fixed degree bounds
make all these tests polynomial in the quotient chart,
even under specializations. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N:ℕ}

theorem characteristic_resultant_eq_product_eval(x:Fin N→ℂ)(p:ℂ[X])(m:ℕ)
    (D:p.natDegree≤m):
    (characteristic x).resultant p N m=∏i:Fin N,p.eval (x i):=by
  calc
    (characteristic x).resultant p N m=(characteristic x).resultant p (characteristic x).natDegree m:=by
      congr 1
      simp [characteristic_natDegree]
    _=∏i:Fin N,p.eval (x i):=by
      unfold characteristic
      rw [resultant_prod_left univ _ _ m]
      · simp only [natDegree_X_sub_C,resultant_X_sub_C_left p m _ D]
      · simp
      · exact D

theorem characteristic_eval_zero_nonzero_iff(x:Fin N→ℂ):
    (characteristic x).eval 0≠0↔∀i,x i≠0:=by
  rw [characteristic_eval,prod_ne_zero_iff]
  simp

theorem characteristic_scaled_resultant_nonzero_iff(x y:Fin N→ℂ)(c:ℂ):
    (characteristic x).resultant ((characteristic y).comp (C c*X)) N N≠0↔
      ∀i j,c*x i-y j≠0:=by
  have D:((characteristic y).comp (C c*X)).natDegree≤N:=by
    calc
      _≤(characteristic y).natDegree*(C c*X).natDegree:=natDegree_comp_le
      _≤N*1:=by
        apply Nat.mul_le_mul
        · simp [characteristic_natDegree]
        · simpa only [pow_one] using natDegree_C_mul_X_pow_le c 1
      _=N:=mul_one N
  rw [characteristic_resultant_eq_product_eval x _ N D,prod_ne_zero_iff]
  simp only [mem_univ,true_implies,eval_comp,eval_mul,eval_C,eval_X,characteristic_eval,prod_ne_zero_iff]

theorem characteristic_derivative_eval_deleted_product(x:Fin N→ℂ)(i:Fin N):
    (characteristic x).derivative.eval (x i)=∏j∈univ.erase i,(x i-x j):=by
  unfold characteristic
  have A:(∏j:Fin N,(X-C (x j)))=(∏j∈univ.erase i,(X-C (x j)))*(X-C (x i)):=by
    exact (prod_erase_mul _ _ (mem_univ i)).symm
  rw [A,derivative_mul,eval_add,eval_mul,eval_mul,derivative_sub,derivative_X,
    derivative_C,sub_zero,eval_one,eval_sub,eval_X,eval_C,sub_self,mul_zero,zero_add,mul_one,eval_prod]
  simp only [eval_sub,eval_X,eval_C]

theorem characteristic_derivative_resultant_nonzero_iff(x:Fin N→ℂ):
    (characteristic x).resultant (characteristic x).derivative N (N-1)≠0↔Function.Injective x:=by
  have D:(characteristic x).derivative.natDegree≤N-1:=by
    simpa [characteristic_natDegree] using natDegree_derivative_le (characteristic x)
  rw [characteristic_resultant_eq_product_eval x _ (N-1) D,prod_ne_zero_iff]
  simp only [mem_univ,true_implies,characteristic_derivative_eval_deleted_product,prod_ne_zero_iff,mem_erase]
  constructor
  · intro H i j E
    by_contra ne
    exact H i j ⟨fun e=>ne e.symm,True.intro⟩ (sub_eq_zero.mpr E)
  · intro H i j hj
    exact sub_ne_zero.mpr (fun E=>hj.1 (H E).symm)

def actualMatterResultantProduct(Y:Flavors)(x y:Fin N→ℂ):ℂ:=
  (characteristic x).eval 0*(characteristic y).eval 0*
    ∏a:Fin 4,(characteristic x).resultant
      ((characteristic y).comp (C (if a.val<2 then Y a else (Y a)⁻¹)*X)) N N

theorem actual_matter_resultant_product_nonzero_iff(Y:Flavors)(ny:∀a,Y a≠0)(x y:Fin N→ℂ):
    actualMatterResultantProduct Y x y≠0↔configurationRegular Y x y:=by
  unfold actualMatterResultantProduct
  simp only [mul_ne_zero_iff,characteristic_eval_zero_nonzero_iff,prod_ne_zero_iff,mem_univ,true_implies,
    characteristic_scaled_resultant_nonzero_iff]
  constructor
  · rintro ⟨⟨nx,ny'⟩,H⟩
    refine ⟨nx,ny',fun i j=>regular_homogeneous_ratio (nx i) ?_⟩
    have A:x i-Y 2*y j≠0:=by
      have G:=H 2 i j
      change (Y 2)⁻¹*x i-y j≠0 at G
      intro E
      apply G
      field_simp [ny 2]
      linear_combination E
    have B:x i-Y 3*y j≠0:=by
      have G:=H 3 i j
      change (Y 3)⁻¹*x i-y j≠0 at G
      intro E
      apply G
      field_simp [ny 3]
      linear_combination E
    exact ⟨mul_ne_zero A B,mul_ne_zero (H 0 i j) (H 1 i j)⟩
  · rintro ⟨nx,ny',R⟩
    refine ⟨⟨nx,ny'⟩,fun a i j=>?_⟩
    have H:=regular_homogeneous_edge (nx i) (R i j)
    fin_cases a
    · exact left_ne_zero_of_mul H.2
    · exact right_ne_zero_of_mul H.2
    · change (Y 2)⁻¹*x i-y j≠0
      intro E
      apply left_ne_zero_of_mul H.1
      change x i-Y 2*y j=0
      field_simp [ny 2] at E
      linear_combination E
    · change (Y 3)⁻¹*x i-y j≠0
      intro E
      apply right_ne_zero_of_mul H.1
      change x i-Y 3*y j=0
      field_simp [ny 3] at E
      linear_combination E

#print axioms characteristic_derivative_resultant_nonzero_iff
#print axioms actual_matter_resultant_product_nonzero_iff
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
