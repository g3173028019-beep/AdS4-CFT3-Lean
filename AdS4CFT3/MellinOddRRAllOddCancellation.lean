import AdS4CFT3.MellinOddRRAllOddCancellationCoefficients
import AdS4CFT3.MellinOddRRAllOddMoments
/-!
# Complete literal RR polynomial cancellation for every physical odd twist

The actual signed Gamma ladder multiplies the cubic
source quotient. Its Bose partner produces only moments
1, k and k(k−1). The three independent exact infinite
moment calculations cancel the complete actual single
pole polynomial, uniformly in every r≥0 and complex t.
No claim about the remaining nonlocal descendant
projection is implied by this polynomial cancellation.
-/
namespace AdS4CFT3.MellinOddRRAllOddCancellation
open Real
open MellinOddRRAllOddWeight (weight)
open MellinOddRRAllOddPolynomialQuotient (s z w p quotient actualT actualU actualSingle C₀ C₀₀ C₀₁ C₀₂ C₁ C₂)
open MellinOddRRAllOddCancellationCoefficients (M₀ M₁ M₂)
open MellinOddRRAllOddSource (single0 single1 single2)
noncomputable section

def tail (r:ℕ) (t:ℂ) (k:ℕ):ℂ:=(π:ℂ)*(weight r k:ℂ)*
  (quotient (s r) t k+quotient (s r) ((z (s r):ℂ)-t) k)

theorem values (r:ℕ) (t:ℂ):
    actualSingle (s r) t+
      C₀ (s r) t*(M₀ r:ℂ)+(C₁ (s r):ℂ)*(M₁ r:ℂ)+(C₂ (s r):ℂ)*(M₂ r:ℂ)=0:=by
  have H0:=congrArg (fun q:ℚ=>(q:ℂ)) (MellinOddRRAllOddCancellationCoefficients.zero_degree r)
  have H1:=congrArg (fun q:ℚ=>(q:ℂ)) (MellinOddRRAllOddCancellationCoefficients.one_degree r)
  have H2:=congrArg (fun q:ℚ=>(q:ℂ)) (MellinOddRRAllOddCancellationCoefficients.two_degree r)
  push_cast at H0 H1 H2
  unfold actualSingle C₀
  linear_combination H0+t*H1+t^2*H2

theorem exact_sum (r:ℕ) (t:ℂ):HasSum (tail r t) (-actualSingle (s r) t):=by
  have H0:=Complex.ofRealCLM.hasSum (MellinOddRRAllOddMoments.summed0 r)
  have H1:=Complex.ofRealCLM.hasSum (MellinOddRRAllOddMoments.summed1 r)
  have H2:=Complex.ofRealCLM.hasSum (MellinOddRRAllOddMoments.summed2 r)
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_natCast,Complex.ofReal_ofNat,
    Complex.ofReal_one] at H0 H1 H2
  have E0:((128:ℂ)/(105*(MellinOddRRAllOddMomentCoefficients.D₀ r:ℂ)*(π:ℂ)))=(M₀ r:ℂ)/π:=by
    unfold M₀;push_cast;ring
  have E1:((16:ℂ)/(35*(MellinOddRRAllOddMomentCoefficients.D₁ r:ℂ)*(π:ℂ)))=(M₁ r:ℂ)/π:=by
    unfold M₁;push_cast;ring
  have E2:((4:ℂ)/(7*(MellinOddRRAllOddMomentCoefficients.D₂ r:ℂ)*(π:ℂ)))=(M₂ r:ℂ)/π:=by
    unfold M₂;push_cast;ring
  push_cast at H0 H1 H2
  rw [E0] at H0
  rw [E1] at H1
  rw [E2] at H2
  have H:=(((H0.mul_left (C₀ (s r) t)).add (H1.mul_left (C₁ (s r):ℂ))).add
    (H2.mul_left (C₂ (s r):ℂ))).mul_left (π:ℂ)
  have X:HasSum (tail r t) _:=H.congr_fun (fun k=>by
    unfold tail
    rw [MellinOddRRAllOddPolynomialQuotient.pair]
    push_cast
    ring)
  have V:=values r t
  convert X using 1
  field_simp [show (π:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero]
  linear_combination -V

def literalDouble (r:ℕ) (t:ℂ) (k:ℕ):ℂ:=(π:ℂ)*(weight r k:ℂ)*
  (actualT (s r) t/(t-(w k:ℂ))+actualU (s r) t/((z (s r):ℂ)-t-(w k:ℂ)))

def nonlocal (r:ℕ) (t:ℂ) (k:ℕ):ℂ:=(π:ℂ)*(weight r k:ℂ)*p (s r) (w k:ℂ)*
  (1/(t-(w k:ℂ))+1/((z (s r):ℂ)-t-(w k:ℂ)))

theorem split (r:ℕ) (t:ℂ) (k:ℕ)
    (H:t-(w k:ℂ)≠0) (K:(z (s r):ℂ)-t-(w k:ℂ)≠0):
    literalDouble r t k=nonlocal r t k+tail r t k:=by
  unfold literalDouble nonlocal tail
  rw [MellinOddRRAllOddPolynomialQuotient.actual_T,
    MellinOddRRAllOddPolynomialQuotient.actual_U]
  conv_lhs=>rw [MellinOddRRAllOddPolynomialQuotient.divide (s r) t k,
    MellinOddRRAllOddPolynomialQuotient.divide (s r) ((z (s r):ℂ)-t) k]
  field_simp [H,K] <;> ring

theorem complete (r:ℕ) (t:ℂ)
    (H:∀k,t-(w k:ℂ)≠0) (K:∀k,(z (s r):ℂ)-t-(w k:ℂ)≠0)
    {v:ℂ} (S:HasSum (nonlocal r t) v):
    HasSum (literalDouble r t) (v-actualSingle (s r) t):=by
  rw [sub_eq_add_neg]
  exact (S.add (exact_sum r t)).congr_fun (fun k=>split r t k (H k) (K k))

#print axioms exact_sum
#print axioms complete
end
end AdS4CFT3.MellinOddRRAllOddCancellation
