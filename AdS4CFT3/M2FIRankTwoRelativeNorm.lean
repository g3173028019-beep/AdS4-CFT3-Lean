import AdS4CFT3.M2FIRankTwoCenterOrthogonality
/-! # An explicit finite Wick/center formula for every primitive relative power
At rank two the traceless quadratic is V=(A₀₀−A₁₁)²/2+2A₀₁A₁₀.
The two terms occupy different oscillator species. Thus each power of
V has a finite *diagonal* sum, including the full (m!)² off-diagonal
multiplicity and the true source-dependent FI gap moment. This is an
exact norm at every degree, not a large-FI estimate or a planar limit. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FIRankTwo
open Finset MvPolynomial M2FIRankTwoColorFlow

def offKey (m:ℕ):Occupation:=Finsupp.single (false,true) m+Finsupp.single (true,false) m
theorem off_is_occupation (m:ℕ):offDiagonal^m=monomial (offKey m) (1:ℂ):=by
  unfold offDiagonal offKey;rw [mul_pow,X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial,one_mul]

theorem off_mass (m:ℕ)(ζ:ℝ):wickMass ζ (offKey m)=(m.factorial:ℂ)^2*(exactGap m ζ:ℂ):=by
  simp [wickMass,wickFactor,offKey,Fintype.prod_prod_type,Fintype.prod_bool,Finsupp.single_apply,pow_two]

theorem off_self (m:ℕ)(ζ:ℝ):polynomialDual ζ (offDiagonal^m) (offDiagonal^m)=
    (m.factorial:ℂ)^2*(exactGap m ζ:ℂ):=by rw [off_is_occupation,dual_monomial,coeff_monomial];simp [off_mass]

theorem off_stationary (slope:ℂ)(m:ℕ):lowerMode slope (offDiagonal^m)=0:=by
  rw [lower_mode_power,off_diagonal_neutral,mul_zero]

def axialCoefficient (j m:ℕ):ℂ:=(j.choose m:ℂ)*(1/2:ℂ)^(j-m)*2^m
def axialPacket (j m:ℕ):MatrixPoly:=(linearMode (-1))^(2*(j-m))*offDiagonal^m

theorem relative_power_splitting (j:ℕ):relativeField^j=∑m∈range (j+1),axialCoefficient j m • axialPacket j m:=by
  unfold relativeField;rw [add_comm,add_pow];apply Finset.sum_congr rfl;intro m _
  unfold axialCoefficient axialPacket
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,map_pow,map_ofNat,map_natCast,
    mul_pow,←pow_mul];ring

theorem axial_orthogonal (ζ:ℝ)(j m k:ℕ)(hm:m≤j)(hk:k≤j)(ne:m≠k):
    polynomialDual ζ (axialPacket j k) (axialPacket j m)=0:=by
  apply unmatched_modes ζ (-1) _ _ (off_stationary _ _) (off_stationary _ _);omega

theorem axial_norm (ζ:ℝ)(j m:ℕ):
    polynomialDual ζ (axialPacket j m) (axialPacket j m)=
      (2^(2*(j-m))*((2*(j-m)).factorial:ℂ))*((m.factorial:ℂ)^2*(exactGap m ζ:ℂ)):=by
  unfold axialPacket;rw [matched_modes ζ (-1) _ _ (off_stationary _ _),off_self]
  norm_num

theorem dual_sum_right {ι:Type*}(ζ:ℝ)(P:MatrixPoly)(S:Finset ι)(Q:ι→MatrixPoly):
    polynomialDual ζ (∑i∈S,Q i) P=∑i∈S,polynomialDual ζ (Q i) P:=by
  induction S using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty];have e:=right_scalar ζ P 0 0;simpa using e
  | insert i S hi ih=>rw [Finset.sum_insert hi,Finset.sum_insert hi,right_sum,ih]

theorem diagonal_weighted_sum {ι:Type*}(ζ:ℝ)(S:Finset ι)(a:ι→ℂ)(P:ι→MatrixPoly)
    (perp:∀i∈S,∀k∈S,i≠k→polynomialDual ζ (P k) (P i)=0):
    polynomialDual ζ (∑k∈S,a k • P k) (∑i∈S,a i • P i)=
      ∑i∈S,(a i)^2*polynomialDual ζ (P i) (P i):=by
  rw [map_sum];apply Finset.sum_congr rfl;intro i hi
  rw [map_smul,dual_sum_right]
  rw [Finset.sum_eq_single i]
  · rw [right_scalar,smul_eq_mul];ring
  · intro k hk ne;rw [right_scalar,perp i hi k hk (Ne.symm ne),mul_zero]
  · exact fun h=>False.elim (h hi)

def relativeSum (j:ℕ)(ζ:ℝ):ℂ:=∑m∈range (j+1),(axialCoefficient j m)^2*
  ((2^(2*(j-m))*((2*(j-m)).factorial:ℂ))*((m.factorial:ℂ)^2*(exactGap m ζ:ℂ)))

theorem exact_relative_Wick_norm (j:ℕ)(ζ:ℝ):
    polynomialDual ζ (relativeField^j) (relativeField^j)=relativeSum j ζ:=by
  rw [relative_power_splitting,diagonal_weighted_sum ζ (range (j+1)) (axialCoefficient j) (axialPacket j)
    (fun i hi k hk ne=>axial_orthogonal ζ j i k (by simpa using Finset.mem_range.mp hi)
      (by simpa using Finset.mem_range.mp hk) ne)]
  unfold relativeSum;simp_rw [axial_norm]

/-- In the unit-jump convention each of the n=s+2j contracted letters
contributes 1/2. The center contributes its free factorial, leaving
exactly the rank-two relative sum above. -/
theorem all_center_relative_norms (s j:ℕ)(ζ:ℝ)(a:TraceType (s+2*j)→ℂ)
    (rep:literalOperator a=separatedOperator s j):
    pairing a a ζ=((2:ℂ)^s*(s.factorial:ℂ))*relativeSum j ζ/(2:ℂ)^(s+2*j):=by
  rw [measured_fischer,rep,real_separated,equal_center_sector,exact_relative_Wick_norm]

#print axioms exact_relative_Wick_norm
#print axioms all_center_relative_norms
end AdS4CFT3.M2FIRankTwo
