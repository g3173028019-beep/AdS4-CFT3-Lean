import AdS4CFT3.MellinOddKKDescendantColumnMarker
import AdS4CFT3.MellinOddKKPrimaryFourLegFactor
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Group.ForwardDiff
/-!
# The exact column degree of a radial Mack descendant

Writing n=d−r and M=J−2r, the extra multiplicative column profile is
(z+k)_n (z+M−k)_n /(z)_n². Its order in the marked column is at most
2n, independently of total spin or of the signed Newton node. The
bound is applied to a genuinely finite fourth-leg composition, not
to an assumed analytic continuation in angular spin.
-/
namespace AdS4CFT3.MellinOddKKDescendantColumnProfile
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKDescendantColumnMarker (delta)
noncomputable section

def profile (z:ℚ) (M n k:ℕ):ℚ:=
  poch (z+k) n*poch (z+M-k) n/(poch z n)^2

theorem quotient {z:ℚ} (hz:0<z) (n k:ℕ):
    poch (z+n) k/poch z k=poch (z+k) n/poch z n:=by
  apply (div_eq_div_iff (positive hz _).ne' (positive hz _).ne').mpr
  rw [mul_comm,←append, mul_comm,←append,Nat.add_comm]

theorem complementary {z:ℚ} (hz:0<z) (M n k:ℕ) (hk:k≤M):
    (poch (z+n) k/poch z k)*(poch (z+n) (M-k)/poch z (M-k))=
      profile z M n k:=by
  rw [quotient hz n k,quotient hz n (M-k)]
  unfold profile
  rw [Nat.cast_sub hk]
  rw [show z+((M:ℚ)-k)=z+M-k by ring];ring

def polynomial (z:ℚ) (M n:ℕ):ℚ[X]:=
  C ((poch z n)^2)⁻¹*((ascPochhammer ℚ n).comp (C z+X)*
                       (ascPochhammer ℚ n).comp (C (z+M)-X))

theorem evaluatedPoch (x:ℚ) (n:ℕ):(ascPochhammer ℚ n).eval x=poch x n:=by
  induction n with
  | zero=>simp [poch]
  | succ n ih=>rw [ascPochhammer_succ_eval,ih,poch];ring

theorem evaluate (z:ℚ) (M n k:ℕ):(polynomial z M n).eval (k:ℚ)=profile z M n k:=by
  simp only [polynomial,eval_mul,eval_C,eval_comp,eval_add,eval_sub,eval_X,evaluatedPoch,profile]
  ring

theorem degree (z:ℚ) (M n:ℕ):(polynomial z M n).natDegree≤2*n:=by
  have D (p:ℚ[X]) (le:p.natDegree≤1):((ascPochhammer ℚ n).comp p).natDegree≤n:=by
    apply natDegree_comp_le.trans
    rw [ascPochhammer_natDegree]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n le
  apply (natDegree_C_mul_le ..).trans ((natDegree_mul_le ..).trans ?_)
  have A:=D (C z+X) (by simp [add_comm])
  have B:=D (C (z+M)-X) ((natDegree_sub_le ..).trans (by simp))
  omega

theorem vanishes (z:ℚ) (M n j:ℕ) (high:2*n<j):delta (profile z M n) j=0:=by
  have Z:=congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt ((degree z M n).trans_lt high)) (0:ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at Z
  simp only [Pi.zero_apply,nsmul_eq_mul,mul_one,zero_add,zsmul_eq_mul,
    Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,evaluate] at Z
  exact Z

theorem parity (z:ℚ) (M n k:ℕ) (hk:k≤M):
    profile z M n (M-k)=profile z M n k:=by
  unfold profile;rw [Nat.cast_sub hk]
  rw [show z+(↑M-(k:ℚ))=z+M-k by ring,show z+M-(↑M-(k:ℚ))=z+k by ring,mul_comm]

#print axioms complementary
#print axioms vanishes
end
end AdS4CFT3.MellinOddKKDescendantColumnProfile
