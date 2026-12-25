import AdS4CFT3.MellinOddKKCrossedContourThreshold
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Roots
/-!
# A positive Hankel moment measure for the odd-charge/physical-spin response

After dividing out the reference scalar, the two crossed Einstein
contours yield h_(b+1+J)/(h_(b+1) h_J), the normalized Hankel kernel
of the arcsine measure on [0,1]. Positivity here concerns different
external charges and physical spins of the *threshold channel*, not
the radial-level/spin matrix whose third determinant can be negative.
-/
namespace AdS4CFT3.MellinOddKKChargeSpinHankelMeasure
open Real Finset Polynomial Set MeasureTheory
open MellinOddKKPrimaryExactProfile (R normalization normalization_ne)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKCrossedContourThreshold (rising_pos)
noncomputable section

def h (n:ℕ):ℚ:=R n (1/2)/R n 1

theorem pos (n:ℕ):0<h n:=div_pos (rising_pos _ (by norm_num)) (rising_pos _ (by norm_num))

theorem cocycle (n m:ℕ) (z:ℚ):R (n+m) z=R n z*R m (z+n) := by
  induction m with
  | zero=>simp [R]
  | succ m ih=>rw [Nat.add_succ,R,R,ih];push_cast;ring

theorem measure_ratio (b J:ℕ):MellinOddKKPrimaryExactProfile.C b J/MellinOddKKPrimaryExactProfile.C b 0=
    h (b+1+J)/(h (b+1)*h J) := by
  have n1:=rising_pos (b+1) (show (0:ℚ)<1 by norm_num)
  have n2:=rising_pos (b+1) (show (0:ℚ)<1/2 by norm_num)
  have j1:=rising_pos J (show (0:ℚ)<1 by norm_num)
  have j2:=rising_pos J (show (0:ℚ)<1/2 by norm_num)
  have w1:=rising_pos (b+1) (z:=(J:ℚ)+1) (by positivity)
  have w2:=rising_pos (b+1) (z:=(J:ℚ)+1/2) (by positivity)
  change (normalization b*R (b+1) (J+1/2)/R (b+1) (J+1)) /
    (normalization b*R (b+1) (0+1/2)/R (b+1) (0+1)) = _
  unfold h
  rw [Nat.add_comm (b+1) J,cocycle J (b+1),cocycle J (b+1)]
  rw [add_comm (1/2:ℚ) _,add_comm (1:ℚ) _]
  simp only [zero_add]
  field_simp [normalization_ne,n1.ne',n2.ne',j1.ne',j2.ne',w1.ne',w2.ne']

theorem measured (b l:ℕ) (small:l≤5):
    spectrum (oddCharge b) 0 l=h (b+1+2*l)/(h (b+1)*h (2*l)) :=
  (MellinOddKKCrossedContourThreshold.match_even b l small).trans (measure_ratio b (2*l))

theorem successive (n:ℕ):h (n+1)=h n*((2*(n:ℚ)+1)/(2*n+2)) := by
  unfold h;rw [R,R]
  field_simp (disch:=first|positivity|exact (rising_pos _ (by norm_num)).ne');ring

def x (θ:ℝ):ℝ:=sin θ^2

theorem real_moment (n:ℕ):(∫θ in 0..π,x θ^n)=π*(h n:ℝ) := by
  simp only [x,←pow_mul,integral_sin_pow_even]
  congr 1
  induction n with
  | zero=>norm_num [h,R]
  | succ n ih=>rw [prod_range_succ,ih,successive];push_cast;rfl

/-- Positivity is strict for every nonzero polynomial: the sine image
contains the entire open unit interval, not merely finitely many nodes. -/
theorem strict (n:ℕ) {P:ℝ[X]} (nonzero:P≠0):
    0<∫θ in 0..π,x θ^n*(P.eval (x θ))^2 := by
  have w:∃t∈Ioo (0:ℝ) 1,P.eval t≠0:=by
    by_contra! empty
    exact nonzero (P.eq_of_infinite_eval_eq 0 ((Set.Ioo_infinite (by norm_num : (0:ℝ)<1)).mono
      (fun t ht=>by simp [empty t ht])))
  obtain ⟨t,ht,v⟩:=w
  have a:0≤sqrt t:=sqrt_nonneg _
  have d:sqrt t≤1:=by rw [sqrt_le_one];exact ht.2.le
  have e:x (arcsin (sqrt t))=t:=by unfold x;rw [sin_arcsin (by linarith) d,sq_sqrt ht.1.le]
  apply intervalIntegral.integral_pos pi_pos
  · exact ((continuous_sin.pow 2).pow n |>.mul ((P.continuous.comp (continuous_sin.pow 2)).pow 2)).continuousOn
  · intro θ _;unfold x;positivity
  · exact ⟨arcsin (sqrt t),⟨arcsin_nonneg.mpr a,(arcsin_le_pi_div_two _).trans (by linarith [pi_pos])⟩,
      by rw [e];exact mul_pos (pow_pos ht.1 n) (sq_pos_of_ne_zero v)⟩

#print axioms measured
#print axioms strict
end
end AdS4CFT3.MellinOddKKChargeSpinHankelMeasure
