import AdS4CFT3.TwistedABJMOriginalClearedJacobian
import AdS4CFT3.TwistedABJMCyclicOnShellHandle
import AdS4CFT3.TwistedABJMOddChainFullRankMeasure
/-! # Cancellation of the *complete* physical Weyl denominator
Each deleted-root product, multiplied by its own holonomy, equals
the actual row vector measure times the N-th power of that root.
The determinant chain rule across both monic characteristic charts
therefore cancels precisely the physical Cartan and vector product,
not merely one Vandermonde. On any genuinely regular Weyl-distinct
Bethe solution the original genus-three universal handle becomes a
smooth quotient-coefficient Jacobian expression with only the
actual matter denominators left. At a finite matter-regular limit
this expression survives even coincident same-node holonomies. -/
noncomputable section
open scoped Classical Matrix Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix Polynomial
variable {N:ℕ}

theorem deleted_root_times_holonomy (x:Fin N→ℂ)(i:Fin N)(nx:x i≠0):
    (∏j∈univ.erase i,(x i-x j))*x i=(x i)^N*(∏j:Fin N,vectorEntry x i j):=by
  have E:(∏j:Fin N,vectorEntry x i j)=∏j∈univ.erase i,(1-x j/x i):=by
    rw [←mul_prod_erase univ (vectorEntry x i) (mem_univ i)]
    rw [show vectorEntry x i i=1 by simp [vectorEntry],one_mul]
    apply prod_congr rfl;intro j hj
    rw [vectorEntry,if_neg (mem_erase.mp hj).1]
  have D:(∏j∈univ.erase i,(x i-x j))=
      x i^(N-1)*(∏j∈univ.erase i,(1-x j/x i)):=by
    have F(j:Fin N):x i-x j=x i*(1-x j/x i):=by field_simp [nx]
    simp_rw [F]
    rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  have P:0<N:=by have h:=i.isLt;omega
  rw [E,D]
  calc
    _=(x i^(N-1)*x i)*(∏j∈univ.erase i,(1-x j/x i)):=by ring
    _=_:=by rw [←pow_succ,show N-1+1=N by omega]

theorem full_deleted_root_measure(z:CoeffPoint N)(nz:∀u,z u≠0):
    (∏u:CoeffIndex N,deletedRootProduct z u)*(∏u:CoeffIndex N,z u)=
      fullDenominator (lowerTuple z) (upperTuple z):=by
  rw [←prod_mul_distrib,Fintype.prod_sum_type]
  change (∏i:Fin N,(∏j∈univ.erase i,(z (.inl i)-z (.inl j)))*z (.inl i))*
      (∏j:Fin N,(∏i∈univ.erase j,(z (.inr j)-z (.inr i)))*z (.inr j))=_
  have L(i:Fin N):(∏j∈univ.erase i,(z (.inl i)-z (.inl j)))*z (.inl i)=
      (z (.inl i))^N*(∏j:Fin N,vectorEntry (lowerTuple z) i j):=deleted_root_times_holonomy _ i (nz _)
  have U(j:Fin N):(∏i∈univ.erase j,(z (.inr j)-z (.inr i)))*z (.inr j)=
      (z (.inr j))^N*(∏i:Fin N,vectorEntry (upperTuple z) j i):=deleted_root_times_holonomy _ j (nz _)
  simp_rw [L,U]
  unfold fullDenominator cartanWeight vectorWeyl lowerTuple upperTuple
  simp only [Fintype.card_fin,mul_pow,prod_mul_distrib]
  ring

theorem true_original_determinant_factor {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint N)(X:Function.Injective (lowerTuple z))(Z:Function.Injective (upperTuple z))
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    (∏u:CoeffIndex N,clearedDenominatorRows Y z u)*
      (originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).det=
      ((Y 0*Y 1)^(N*N)*(quotientJacobian k τ Y (coefficientMap z)).det)*
        fullDenominator (lowerTuple z) (upperTuple z):=by
  have E:=congrArg Matrix.det (original_logJacobian_equals_quotient ny B z X Z R S)
  rw [det_mul,det_mul,det_diagonal,det_diagonal,exact_quotient_cleared_det] at E
  have nz(u:CoeffIndex N):z u≠0:=by cases u with
    | inl i=>exact R.1 i
    | inr j=>exact R.2.1 j
  rw [mul_assoc,full_deleted_root_measure z nz] at E
  exact E.symm

theorem genuine_full_denominator_nonzero {Y:Flavors}{z:CoeffPoint N}
    (X:Function.Injective (lowerTuple z))(Z:Function.Injective (upperTuple z))
    (R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    fullDenominator (lowerTuple z) (upperTuple z)≠0:=by
  unfold fullDenominator cartanWeight
  exact mul_ne_zero (prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (mul_ne_zero (R.1 i) (R.2.1 i))))
    (mul_ne_zero (Star.OddChain.vector_weyl_nonzero_of_distinct _ X R.1)
      (Star.OddChain.vector_weyl_nonzero_of_distinct _ Z R.2.1))

def extendedWeylHandle(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):ℂ:=
  (-1:ℂ)^(N^2)*((Y 0*Y 1)^(N*N)*(quotientJacobian k τ Y (coefficientMap z)).det)^2*
    chiralNumerator Y (lowerTuple z) (upperTuple z)/
    (∏u:CoeffIndex N,clearedDenominatorRows Y z u)^2

theorem true_genus_three_handle_quotient {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint N)(X:Function.Injective (lowerTuple z))(Z:Function.Injective (upperTuple z))
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    handleElement k τ Y (lowerTuple z) (upperTuple z)=extendedWeylHandle k τ Y z:=by
  have E:=true_original_determinant_factor ny B z X Z R S
  have A:fullDenominator (lowerTuple z) (upperTuple z)≠0:=genuine_full_denominator_nonzero X Z R
  have D:(∏u:CoeffIndex N,clearedDenominatorRows Y z u)≠0:=
    prod_ne_zero_iff.mpr (fun u _=>genuine_denominator_rows_nonzero R u)
  have detRatio:(originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).det/
      fullDenominator (lowerTuple z) (upperTuple z)=
      ((Y 0*Y 1)^(N*N)*(quotientJacobian k τ Y (coefficientMap z)).det)/
        (∏u:CoeffIndex N,clearedDenominatorRows Y z u):=by
    field_simp [A,D]
    linear_combination E
  unfold handleElement extendedWeylHandle
  rw [original_on_solutions S,Fintype.card_fin]
  calc
    _=(-1:ℂ)^(N^2)*
        ((originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).det/
          fullDenominator (lowerTuple z) (upperTuple z))^2*
        chiralNumerator Y (lowerTuple z) (upperTuple z):=by rw [div_pow];simp only [div_eq_mul_inv];ring
    _=_:=by rw [detRatio,div_pow];simp only [div_eq_mul_inv];ring

#print axioms true_genus_three_handle_quotient
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
