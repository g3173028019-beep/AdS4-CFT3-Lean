import AdS4CFT3.MellinOddRRAllOddPolynomialQuotient
import AdS4CFT3.MellinOddRRAllOddMomentCoefficients
/-!
# All-odd cancellation of the literal single and double quotient

Each t degree of the true rational single source exactly
cancels its signed infinite double quotient moment.
The three moment values exclude the common pi, which
cancels the pi of the original double Gamma ladder.
The statement is uniform for every physical s=7+2r.
-/
namespace AdS4CFT3.MellinOddRRAllOddCancellationCoefficients
open MellinOddRRAllOddPolynomialQuotient (s F A₃ A₂ A₁ z C₀₀ C₀₁ C₀₂ C₁ C₂)
open MellinOddRRAllOddMomentCoefficients (D₀ D₁ D₂ half_nonzero)
open MellinOddRRAllOddSource (single0 single1 single2 single0_exact single1_exact single2_exact odd_admissible)
noncomputable section

def M₀ (r:ℕ):ℚ:=128/(105*D₀ r)
def M₁ (r:ℕ):ℚ:=16/(35*D₁ r)
def M₂ (r:ℕ):ℚ:=4/(7*D₂ r)

theorem zero_degree (r:ℕ):
    single0 (s r)+C₀₀ (s r)*M₀ r+C₁ (s r)*M₁ r+C₂ (s r)*M₂ r=0:=by
  rw [single0_exact (s r) (odd_admissible r)]
  unfold s C₀₀ C₁ C₂ F A₃ A₂ A₁ z M₀ M₁ M₂ D₀ D₁ D₂
  have H:2*(r:ℚ)-1≠0:=half_nonzero r
  have Q:2*(r:ℚ)+1≠0:=by positivity
  have R:2*(r:ℚ)+3≠0:=by positivity
  have H':(7+2*(r:ℚ)-8)≠0:=by intro T;apply H;linarith
  have Q':(7+2*(r:ℚ)-6)≠0:=by intro T;apply Q;linarith
  field_simp [H,Q,R,H',Q'] <;> ring

theorem one_degree (r:ℕ):
    single1 (s r)+C₀₁ (s r)*M₀ r=0:=by
  rw [single1_exact (s r) (odd_admissible r)]
  unfold s C₀₁ F A₃ z M₀ D₀
  have H:2*(r:ℚ)-1≠0:=half_nonzero r
  have Q:2*(r:ℚ)+1≠0:=by positivity
  have R:2*(r:ℚ)+3≠0:=by positivity
  have H':(7+2*(r:ℚ)-8)≠0:=by intro T;apply H;linarith
  have Q':(7+2*(r:ℚ)-6)≠0:=by intro T;apply Q;linarith
  field_simp [H,Q,R,H',Q'] <;> ring

theorem two_degree (r:ℕ):
    single2 (s r)+C₀₂ (s r)*M₀ r=0:=by
  rw [single2_exact (s r) (odd_admissible r)]
  unfold s C₀₂ F A₃ M₀ D₀
  have H:2*(r:ℚ)-1≠0:=half_nonzero r
  have Q:2*(r:ℚ)+1≠0:=by positivity
  have R:2*(r:ℚ)+3≠0:=by positivity
  have H':(7+2*(r:ℚ)-8)≠0:=by intro T;apply H;linarith
  have Q':(7+2*(r:ℚ)-6)≠0:=by intro T;apply Q;linarith
  field_simp [H,Q,R,H',Q'] <;> ring

#print axioms zero_degree
#print axioms one_degree
#print axioms two_degree
end
end AdS4CFT3.MellinOddRRAllOddCancellationCoefficients
