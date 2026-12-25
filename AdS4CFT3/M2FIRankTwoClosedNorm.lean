import AdS4CFT3.M2FIRankTwoEulerTransform
import AdS4CFT3.M2FIRankTwoRelativeNorm
/-! # Product, rather than a Wick sum, for every interacting relative norm
The unit-jump-normalized norm of V^j equals
  ∏_{l=1}^j 2l(l²+ζ²)/(2l+1).
Thus adding one physical V has the exact ladder slope at every real FI.
Restoring s center traces multiplies the norm by s!, and the physical
shift-algebra convention which uses V/2 divides it by 4^j. -/
noncomputable section
namespace AdS4CFT3.M2FIRankTwo
open Finset MvPolynomial M2FIRankTwoColorFlow AxialTransform

theorem axial_series_weight (j m:ℕ)(small:m≤j):
    (axialCoefficient j m)^2*(2^(2*(j-m))*((2*(j-m)).factorial:ℂ))*(m.factorial:ℂ)^2=
      (4:ℂ)^j*(j.factorial:ℂ)^2*(binomialAxial (j-m):ℂ):=by
  have hs:(j.choose m:ℂ)*(m.factorial:ℂ)*((j-m).factorial:ℂ)=(j.factorial:ℂ):=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial small
  have hc(k:ℕ):(k.centralBinom:ℂ)*(k.factorial:ℂ)^2=((2*k).factorial:ℂ):=by
    have e:=Nat.choose_mul_factorial_mul_factorial (by omega : k≤2*k)
    rw [show 2*k-k=k by omega] at e
    unfold Nat.centralBinom;rw [pow_two,←mul_assoc];exact_mod_cast e
  have split:(4:ℂ)^j=(4:ℂ)^m*4^(j-m):=by rw [←pow_add,show m+(j-m)=j by omega]
  have doub (k:ℕ):(2:ℂ)^(2*k)=((2:ℂ)^k)^2:=by rw [←pow_mul,Nat.mul_comm k 2]
  have four (k:ℕ):(4:ℂ)^k=((2:ℂ)^k)^2:=by
    rw [show (4:ℂ)=2^2 by norm_num,←pow_mul,doub]
  unfold axialCoefficient binomialAxial
  push_cast
  rw [split,←hs,←hc,doub,four m,four (j-m),div_pow,one_pow]
  field_simp <;>ring

theorem actual_relative_sum (j:ℕ)(ζ:ℝ):
    relativeSum j ζ=(4:ℂ)^j*(j.factorial:ℂ)^2*(relativeMoment j ζ:ℂ):=by
  have conv:PowerSeries.coeff j (H ζ)=∑m∈range (j+1),exactGap m ζ*binomialAxial (j-m):=by
    rw [H,mul_comm B (G ζ),PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>PowerSeries.coeff a (G ζ)*PowerSeries.coeff b B)]
    simp only [G,B,PowerSeries.coeff_mk]
  rw [←exact_resummation,conv,Complex.ofReal_sum,mul_sum,relativeSum]
  apply sum_congr rfl;intro m hm
  rw [Complex.ofReal_mul,show (4:ℂ)^j*(j.factorial:ℂ)^2*((exactGap m ζ:ℂ)*(binomialAxial (j-m):ℂ))=
    ((4:ℂ)^j*(j.factorial:ℂ)^2*(binomialAxial (j-m):ℂ))*(exactGap m ζ:ℂ) by ring,
    ←axial_series_weight j m (by simpa using mem_range.mp hm)]
  ring

/-- This product is strictly positive and even in real FI; it does not
come from positivity of the oscillatory two-eigenvalue integrand. -/
def relativeSquared (j:ℕ)(ζ:ℝ):ℝ:=
  ∏m∈range j,(2*((m:ℝ)+1)*(((m:ℝ)+1)^2+ζ^2))/(2*m+3)

theorem physical_relative_step (j:ℕ)(ζ:ℝ):
    relativeSquared (j+1) ζ=relativeSquared j ζ*(2*((j:ℝ)+1)*(((j:ℝ)+1)^2+ζ^2)/(2*j+3)):=by
  rw [relativeSquared,prod_range_succ];rfl

theorem relative_squared_positive (j:ℕ)(ζ:ℝ):0<relativeSquared j ζ:=by
  apply Finset.prod_pos;intro i _;positivity

theorem series_normalization (j:ℕ)(ζ:ℝ):
    (j.factorial:ℝ)^2*relativeMoment j ζ=relativeSquared j ζ:=by
  induction j with
  | zero=>simp [relativeMoment,relativeSquared]
  | succ j ih=>
    rw [physical_relative_step,←ih,Nat.factorial_succ,relativeMoment,prod_range_succ]
    change ((((j+1)*j.factorial:ℕ):ℝ))^2*
      ((relativeMoment j ζ)*((4*((j:ℝ)+1)^2+4*ζ^2)/((2*j+2)*(2*j+3))))=_
    push_cast
    have hp:2*(j:ℝ)+2≠0:=by positivity
    have hq:2*(j:ℝ)+3≠0:=by positivity
    field_simp [hp,hq];ring

theorem closed_measured_norm (s j:ℕ)(ζ:ℝ)(a:TraceType (s+2*j)→ℂ)
    (rep:literalOperator a=separatedOperator s j):
    pairing a a ζ=(s.factorial:ℂ)*(relativeSquared j ζ:ℂ):=by
  rw [all_center_relative_norms s j ζ a rep,actual_relative_sum,←series_normalization]
  push_cast
  rw [pow_add,show (2:ℂ)^(2*j)=(4:ℂ)^j by rw [pow_mul];norm_num]
  field_simp <;>ring

#print axioms actual_relative_sum
#print axioms closed_measured_norm
end AdS4CFT3.M2FIRankTwo
