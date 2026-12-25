import AdS4CFT3.M2DunklFiniteRadialProduct
/-! # Closed collective Hamiltonian in Weyl power sums
After summing the exact two-color radial drift, its first nontrivial
action splits a physical power sum into two genuine traces. No root
spacing is assumed and the finite-N self-pair subtraction is kept.
Every symbolic c in this file is a polynomial-model parameter. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}

theorem polarization_series (x y:Wave N)(m:ℕ):
    dividedPowers x y (m+1)=∑k∈range (m+1),x^k*y^(m-k):=by
  induction m with
  | zero=>simp [dividedPowers]
  | succ m ih=>
    have rest:y*(∑k∈range (m+1),x^k*y^(m-k))=∑k∈range (m+1),x^k*y^(m+1-k):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro k km
      have ke:=Finset.mem_range.mp km
      rw [show m+1-k=(m-k)+1 by omega,pow_succ];ring
    rw [dividedPowers,ih,rest,Finset.sum_range_succ (fun k=>x^k*y^(m+1-k)) (m+1)]
    simp only [Nat.sub_self,pow_zero,mul_one];exact add_comm _ _

theorem equal_endpoint_series (x:Wave N)(m:ℕ):
    dividedPowers x x (m+1)=(m+1:ℕ)*x^m:=by
  rw [polarization_series]
  have eq(k:ℕ)(km:k∈range (m+1)):x^k*x^(m-k)=x^m:=by
    rw [←pow_add];congr 1;have h:=mem_range.mp km;omega
  rw [Finset.sum_congr rfl eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem all_color_pairs (m:ℕ):
    (∑i:Fin N,∑j:Fin N,dividedPowers (X i) (X j) (m+1))=
      ∑r∈range (m+1),powerSum N r*powerSum N (m-r):=by
  simp only [polarization_series]
  calc
    _=∑i:Fin N,∑r∈range (m+1),∑j:Fin N,(X i)^r*(X j)^(m-r):=by
      apply Finset.sum_congr rfl;intro i _;exact Finset.sum_comm
    _=∑r∈range (m+1),∑i:Fin N,∑j:Fin N,(X i)^r*(X j)^(m-r):=Finset.sum_comm
    _=_:=by apply Finset.sum_congr rfl;intro r _;simp only [powerSum,Finset.sum_mul,Finset.mul_sum];exact Finset.sum_comm

theorem omit_self_pairs (f:Fin N→Fin N→Wave N):
    (∑i:Fin N,∑j:Fin N,if i=j then 0 else f i j)=(∑i:Fin N,∑j:Fin N,f i j)-∑i:Fin N,f i i:=by
  have one(i j:Fin N):(if i=j then 0 else f i j)=f i j-(if j=i then f i i else 0):=by
    by_cases e:i=j
    · subst j;simp
    · simp [e,Ne.symm e]
  simp only [one,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem split_join_row (m:ℕ):
    (∑i:Fin N,∑j:Fin N,if i=j then 0 else dividedPowers (X i) (X j) (m+1))=
      (∑r∈range (m+1),powerSum N r*powerSum N (m-r))-(m+1:ℕ)*powerSum N m:=by
  rw [omit_self_pairs,all_color_pairs];simp only [equal_endpoint_series,←Finset.mul_sum,powerSum]

/-- L p_{m+2}=(m+2)[(m+1)(1+c)p_m−c Σ p_r p_{m−r}].
The m=0 self-pair subtraction is physically visible, even at N=1. -/
theorem collective_power_sum (c:ℂ)(m:ℕ):
    radialLaplacian c (powerSum N (m+2))=
      ((m+2:ℕ):Wave N)*(((m+1:ℕ):Wave N)*(1+C c)*powerSum N m-
        C c*∑r∈range (m+1),powerSum N r*powerSum N (m-r)):=by
  rw [explicit_radial_power,split_join_row,C_eq_natCast,C_eq_natCast];ring

theorem complete_power_contact (c:ℂ)(m:ℕ)(F:Wave N)(inv:F.IsSymmetric):
    radialLaplacian c (powerSum N (m+2)*F)-powerSum N (m+2)*radialLaplacian c F=
      ((m+2:ℕ):Wave N)*((((m+1:ℕ):Wave N)*(1+C c)*powerSum N m-
      C c*∑r∈range (m+1),powerSum N r*powerSum N (m-r))*F+
        2*∑i:Fin N,(X i)^(m+1)*pderiv i F):=by
  rw [physical_radial_product _ _ _ (powers_are_invariant _) inv,collective_power_sum]
  simp only [power_gradient,C_eq_natCast,mul_assoc,←Finset.mul_sum];ring

def euler (F:Wave N):Wave N:=∑i:Fin N,X i*pderiv i F
theorem number_of_branes:powerSum N 0=(N:Wave N):=by simp [powerSum]
theorem oscillator_contact (c:ℂ)(F:Wave N)(inv:F.IsSymmetric):
    radialLaplacian c (powerSum N 2*F)-powerSum N 2*radialLaplacian c F=
      4*euler F+2*(N:Wave N)*(1-C c*((N:Wave N)-1))*F:=by
  have eq:=complete_power_contact c 0 F inv
  simp only [Nat.zero_add,pow_one,Finset.sum_range_one,Nat.sub_zero,number_of_branes,
    Nat.cast_one,one_mul,Nat.cast_ofNat] at eq
  rw [eq];unfold euler;ring

#print axioms collective_power_sum
#print axioms complete_power_contact
#print axioms oscillator_contact
end AdS4CFT3.M2DunklFinite

