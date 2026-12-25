import AdS4CFT3.MellinOddKKChargeSpinHankelMeasure
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Data.Nat.Factorial.DoubleFactorial
/-!
# Finite-radius even digamma residue from an adjacent odd threshold

The scalar even Einstein×R⁴ inversion contains a curvature-only digamma
piece in addition to d(m)/112. We retain its actual factorial and
double-factorial normalization. At shell m+1 the digamma piece is a
positive rational vertex factor times the *square* of the preceding
odd-charge crossed Einstein contour, stripped only of its signed tensor
factor. This uses no continuum approximation. The one-loop inverse
Mellin residue formula providing the even expression is an archived
input; the analytic odd/even identification below is independent.
-/
namespace AdS4CFT3.MellinEvenOddFiniteCurvature
open Real Filter Finset
open scoped Topology
open MellinOddKKPrimaryExactProfile (C normalization normalization_ne R)
open MellinOddKKChargeSpinHankelMeasure (h pos successive)
noncomputable section

/-- The half-factorial and factorial convention of the even [0040]
inversion. Keeping 2m−1 as a Nat subtraction includes m=0 correctly. -/
def halfFact (m:ℕ):ℚ:=(Nat.doubleFactorial (2*m-1):ℚ)/2^m

def d (m:ℕ):ℚ:=10*(m:ℚ)^2+45*m+38

def even (m:ℕ):ℚ:=9*halfFact m^2*(2*(m:ℚ)+1)*(2*(m:ℚ)+3)/
    (224*(m.factorial:ℚ)^2*((m:ℚ)+1)^2*((m:ℚ)+2)^2*((m:ℚ)+3)*((m:ℚ)+4))

def vertex (m:ℕ):ℚ:=9*(2*(m:ℚ)+1)*(2*(m:ℚ)+3)/
    (224*((m:ℚ)+1)^2*((m:ℚ)+2)^2*((m:ℚ)+3)*((m:ℚ)+4))

theorem odd_factor (m:ℕ):Nat.doubleFactorial (2*(m+1)-1)=(2*m+1)*Nat.doubleFactorial (2*m-1) :=by
  cases m with
  | zero=>rfl
  | succ n=>
    have E:2*(n+1+1)-1=(2*(n+1)-1)+2:=by omega
    rw [E,Nat.doubleFactorial_add_two]
    congr 1 <;> omega

theorem half_step (m:ℕ):halfFact (m+1)=((2*(m:ℚ)+1)/2)*halfFact m :=by
  unfold halfFact;rw [odd_factor,pow_succ];push_cast;ring

theorem weight (m:ℕ):halfFact m/(m.factorial:ℚ)=h m :=by
  induction m with
  | zero=>norm_num [halfFact,h,R]
  | succ m ih=>
    rw [half_step,Nat.factorial_succ,successive,←ih];push_cast
    field_simp (disch:=positivity) <;> ring

theorem paired (m:ℕ):even m=vertex m*h m^2 :=by
  rw [←weight];unfold even vertex
  field_simp (disch:=positivity) <;> ring

theorem tensor_stripped (m:ℕ):C m 0/normalization m=h (m+1) :=by
  change (normalization m*R (m+1) (0+1/2)/R (m+1) (0+1))/normalization m=_
  simp only [zero_add,h];field_simp [normalization_ne]

/-- The even twist is 2m+4 and the independently crossed odd primary
is at p=2m+3, with its actual tensor normalization before squaring. -/
theorem cross_parity (m:ℕ):even (m+1)=vertex (m+1)*(C m 0/normalization m)^2 :=by
  rw [tensor_stripped,paired]

theorem wallis (m:ℕ):Real.Wallis.W m*(2*(m:ℝ)+1)*(h m:ℝ)^2=1 :=by
  induction m with
  | zero=>norm_num [Real.Wallis.W,h,R]
  | succ m ih=>
    rw [Real.Wallis.W_succ,successive];push_cast
    calc _=Real.Wallis.W m*(2*(m:ℝ)+1)*(h m:ℝ)^2:=by
          field_simp (disch:=positivity) <;> ring
         _=1:=ih

def shellWeight (m:ℕ):ℝ:=((m:ℝ)+1/2)*(h m:ℝ)^2

theorem normalized (m:ℕ):shellWeight m=1/(2*Real.Wallis.W m) :=by
  unfold shellWeight;apply (eq_div_iff (mul_pos two_pos (Real.Wallis.W_pos m)).ne').2
  linarith only [wallis m,show ((m:ℝ)+1/2)*(h m:ℝ)^2*(2*Real.Wallis.W m)=
    Real.Wallis.W m*(2*(m:ℝ)+1)*(h m:ℝ)^2 by ring]

theorem flat:Tendsto shellWeight atTop (𝓝 (1/π)) :=by
  have t:=(tendsto_const_nhds (x:=(1:ℝ))).div (Real.Wallis.tendsto_W_nhds_pi_div_two.const_mul 2)
    (by positivity:2*(π/2)≠0)
  rw [show 2*(π/2)=π by ring] at t
  exact t.congr' (.of_forall fun m=>(normalized m).symm)

#print axioms cross_parity
#print axioms flat
end
end AdS4CFT3.MellinEvenOddFiniteCurvature
