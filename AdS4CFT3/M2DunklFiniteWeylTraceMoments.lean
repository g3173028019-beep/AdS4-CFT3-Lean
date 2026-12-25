import AdS4CFT3.M2DunklFiniteMixedNonlinearWard
/-! # Normalized finite-N mixed trace generators and their ordered products
The paper's t_{a,b} has a copies of D (the first coordinate) and b
copies of x, with uniform Weyl ordering and ε₁=1. The unnormalized
source coefficient has binomial multiplicity. Inactive indices vanish
by the actual polynomial degree, not by a fictitious negative trace. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset
variable {N:ℕ}{A:Type*}[Ring A]
theorem degree_support (x d:A)(n j:ℕ)(h:n<j):((formalPencil x d)^n).coeff j=0:=by
  induction n generalizing j with
  | zero=>
    cases j with
    | zero=>omega
    | succ j=>rw [pow_zero,Polynomial.coeff_one,if_neg (Nat.succ_ne_zero j)]
  | succ n ih=>
    cases j with
    | zero=>omega
    | succ j=>
      rw [pow_succ',polar_rec_succ,ih (j+1) (by omega),ih j (by omega),mul_zero,mul_zero,add_zero]

theorem highest_coefficient (x d:A)(n:ℕ):((formalPencil x d)^n).coeff n=d^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ',polar_rec_succ,degree_support x d n (n+1) (by omega),ih,mul_zero,zero_add,pow_succ']

theorem raw_outside_triangle (c:ℂ)(d j:ℕ)(h:d<j):rawMixed N c d j=0:=by
  simp only [rawMixed,formalMeasuredMoment,Polynomial.finsetSum_coeff,degree_support _ _ d j h,
    Finset.sum_const_zero]

def mixedTrace (N:ℕ)(c:ℂ)(a b:ℕ):Endo N:=
  (((a+b).choose a:ℂ)⁻¹) • rawMixed N c (a+b) a

theorem true_trace_multiplicity (c:ℂ)(d j:ℕ):
    rawMixed N c d j=(d.choose j:ℂ) • mixedTrace N c j (d-j):=by
  by_cases h:j≤d
  · rw [mixedTrace,show j+(d-j)=d by omega,smul_smul,mul_inv_cancel₀,one_smul]
    exact_mod_cast (Nat.choose_pos h).ne'
  · have lt:d<j:=by omega
    rw [raw_outside_triangle c d j lt,Nat.choose_eq_zero_of_lt lt,Nat.cast_zero,zero_smul]

theorem normalized_position (c:ℂ)(b:ℕ):mixedTrace N c 0 b=tracePosition N b:=by
  simp [mixedTrace,rawMixed,unshifted_pencil]

theorem normalized_momentum (c:ℂ)(a:ℕ):mixedTrace N c a 0=traceMomentum N c a:=by
  simp only [mixedTrace,Nat.add_zero,Nat.choose_self,Nat.cast_one,inv_one,one_smul,rawMixed,
    formalMeasuredMoment,Polynomial.finsetSum_coeff,highest_coefficient,traceMomentum]

def normalizedPair (N:ℕ)(c:ℂ)(m j:ℕ):Endo N:=
  ∑s∈range (m+1),∑z∈Finset.antidiagonal j,
    ((((s:ℂ)+1)*(((m-s:ℕ):ℂ)+1))*(s.choose z.1:ℂ)*((m-s).choose z.2:ℂ)) •
      (mixedTrace N c z.1 (s-z.1)*mixedTrace N c z.2 (m-s-z.2))

theorem physical_ordered_pair (c:ℂ)(m j:ℕ):pairCoefficient N c m j=normalizedPair N c m j:=by
  unfold pairCoefficient normalizedPair
  apply Finset.sum_congr rfl;intro s _
  rw [Finset.smul_sum];apply Finset.sum_congr rfl;intro z _
  rw [true_trace_multiplicity c s z.1,true_trace_multiplicity c (m-s) z.2]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul];congr 1;ring

#print axioms true_trace_multiplicity
#print axioms physical_ordered_pair
end AdS4CFT3.M2DunklFinite
