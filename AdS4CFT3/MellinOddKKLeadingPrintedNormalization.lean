import AdS4CFT3.MellinOddKKPrimaryWardGammaRatio
import Mathlib.Data.Nat.Factorial.DoubleFactorial
/-!
# Published ACR threshold absolute normalization without an optical import

The ancillary 3dnotebook2.nb in arXiv:2207.11138v3 gives the
independent odd-charge 22pp treeOPEForm at radial order zero as
the paired half-factorials below. These are defined directly with
double factorial, not by any Ward-source recursion. The explicit
minus sign compares that ancillary convention with the project's
signed Einstein normalization; it is not an arbitrary rephasing
of every multiplet in the theory.
-/
namespace AdS4CFT3.MellinOddKKLeadingPrintedNormalization
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryWardGammaRatio (core)
noncomputable section

def p (b:ℕ):ℚ:=2*(b:ℚ)+3
def half (n:ℕ):ℚ:=(Nat.doubleFactorial (2*n-1):ℚ)/2^n
def f (n:ℕ):ℚ:=n.factorial
def printed (b J:ℕ):ℚ:=(-1:ℚ)^(b+2)*2^(2*b+7)*(p b)^2*f J*half (J+b+1)/
  (half J*f (J+b+1))
def gravity (b:ℕ):ℚ:=(-1:ℚ)^(b+3)*16*2^(2*b+3)*(p b)^2*half (b+1)/f (b+1)

theorem half_poch (n:ℕ):half n=poch (1/2) n:=by
  induction n with
  | zero=>norm_num [half,poch,Nat.doubleFactorial]
  | succ n ih=>
    rw [poch,←ih];unfold half
    cases n with
    | zero=>norm_num [Nat.doubleFactorial]
    | succ n=>
      rw [show 2*(n+1+1)-1=(2*(n+1)-1)+2 by omega,Nat.doubleFactorial_add_two,pow_succ]
      push_cast;rw [Nat.cast_sub (by omega:1≤2*(n+1))];push_cast;ring

theorem f_poch (n:ℕ):f n=poch 1 n:=by
  induction n with
  | zero=>norm_num [f,poch]
  | succ n ih=>unfold f at ih ⊢;rw [Nat.factorial_succ,Nat.cast_mul,ih,poch];push_cast;ring

theorem shifted (b J:ℕ):
    poch ((p b)/2) J=half (J+b+1)/half (b+1) ∧
    poch ((p b)/2+1/2) J=f (J+b+1)/f (b+1):=by
  have H {a:ℚ} (h:0<a):poch (a+((b+1:ℕ):ℚ)) J=poch a (J+b+1)/poch a (b+1):=by
    apply (eq_div_iff (positive h _).ne').mpr
    rw [mul_comm,←append];congr 1;omega
  simp only [half_poch,f_poch];constructor
  · rw [show p b/2=1/2+((b+1:ℕ):ℚ) by unfold p;push_cast;ring,H (by norm_num)]
  · rw [show p b/2+1/2=1+((b+1:ℕ):ℚ) by unfold p;push_cast;ring,H (by norm_num)]

theorem signed (b J:ℕ):gravity b*core (p b/2) J= -printed b J:=by
  obtain ⟨A,B⟩:=shifted b J
  unfold gravity printed core;rw [A,B,←half_poch,
    show b+3=(b+2)+1 by omega,pow_succ,show 2*b+7=(2*b+3)+4 by omega,pow_add]
  have H:half (b+1)≠0:=by rw [half_poch];exact (positive (by norm_num) _).ne'
  have F:f (b+1)≠0:=by unfold f;positivity
  have C:f (J+b+1)≠0:=by unfold f;positivity
  have E:half J≠0:=by rw [half_poch];exact (positive (by norm_num) _).ne'
  change _= -(_ * (J.factorial:ℚ)*_/_)
  field_simp [H,F,C,E] <;> ring

#print axioms signed
end
end AdS4CFT3.MellinOddKKLeadingPrintedNormalization
