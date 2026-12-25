import AdS4CFT3.MellinOddKKNewtonTopThreeSteps
import AdS4CFT3.MellinOddKKLowestWaveTopMark
/-!
# Closed ratios of the actual three top Newton differences

The first ratio is linear in the original spin. The second
ratio obeys a polynomial increment whose exact antiderivative
is the quartic below. Both are proved from the original
signed depth recursion and its true constant-column boundary;
they are not polynomial extrapolations of low-depth values.
The leading marked coefficient remains the previously proved
physical falling-factorial/rising-factorial product.
-/
namespace AdS4CFT3.MellinOddKKNewtonTopThreeRatios
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKDescendantColumnProfile (profile)
open MellinOddKKNewtonDeficitRecurrence (deficit)
open MellinOddKKNewtonTopThreeSteps (top one two)
noncomputable section

theorem initial (z:ℚ) (M:ℕ):
    deficit z M 0 0=1 ∧ deficit z M 0 1=0 ∧ deficit z M 0 2=0:=by
  norm_num [deficit,delta,profile,poch]

theorem ratio_one {z:ℚ} (hz:0<z) (M d:ℕ):
    deficit z M (d+1) 1=((2*((d+1:ℕ):ℚ)-1-M)/2)*deficit z M (d+1) 0:=by
  induction d with
  | zero=>
    have E:=one hz M 0
    have T:=top hz M 0
    rw [(initial z M).1,(initial z M).2.1] at E
    rw [(initial z M).1] at T
    norm_num at E T ⊢
    apply (mul_left_inj' (show z^2≠0 by positivity)).mp
    linear_combination E-((1-(M:ℚ))/2)*T
  | succ d ih=>
    have E:=one hz M (d+1)
    have T:=top hz M (d+1)
    rw [ih] at E
    apply (mul_left_inj' (show (z+((d+1:ℕ):ℚ))^2≠0 by positivity)).mp
    push_cast at E T ⊢
    linear_combination E-((2*((d:ℚ)+1)+1-M)/2)*T

theorem ratio_one_weighted {z:ℚ} (hz:0<z) (M D:ℕ):
    2*(D:ℚ)*deficit z M D 1=
      2*(D:ℚ)*((2*(D:ℚ)-1-M)/2)*deficit z M D 0:=by
  cases D with
  | zero=>norm_num
  | succ d=>rw [ratio_one hz M d];ring

def numerator (z M d:ℚ):ℚ:=
  2*d^4-2*d^3*M-5*d^3+d^2*M^2/2+5*d^2*M/2-d^2*z+4*d^2-
    d*M^2/2-d*M*z-d*M/2-d*z^2+d*z-d

theorem increment (z M d:ℚ):
    numerator z M (d+1)=numerator z M d-
      ((z+d)*(z+M+d)+2*M*d-4*d^2)-
      (M-4*d+1)*(2*d*((2*d-1-M)/2)):=by
  unfold numerator;ring

theorem ratio_two {z:ℚ} (hz:0<z) (M D:ℕ):
    2*(D:ℚ)*(2*(D:ℚ)-1)*deficit z M D 2=
      numerator z M D*deficit z M D 0:=by
  induction D with
  | zero=>norm_num [numerator]
  | succ D ih=>
    have E:=two hz M D
    have T:=top hz M D
    have O:=ratio_one_weighted hz M D
    have P:(z+(D:ℚ))^2≠0:=by positivity
    apply (mul_left_inj' P).mp
    push_cast
    rw [increment]
    linear_combination ((2*(D:ℚ)+2)*(2*(D:ℚ)+1))*E-
      (numerator z M D-((z+D)*(z+M+D)+2*(M:ℚ)*D-4*(D:ℚ)^2)-
        (M-4*(D:ℚ)+1)*(2*(D:ℚ)*((2*(D:ℚ)-1-M)/2)))*T+
      ((2*(D:ℚ)+2)*(2*(D:ℚ)+1))*(M-4*(D:ℚ)+1)*O-
      ((2*(D:ℚ)+2)*(2*(D:ℚ)+1))*ih

theorem ratio_two_div {z:ℚ} (hz:0<z) (M D:ℕ) (D0:0<D):
    deficit z M D 2=numerator z M D*deficit z M D 0/(2*(D:ℚ)*(2*(D:ℚ)-1)):=by
  have P:(2*(D:ℚ)*(2*(D:ℚ)-1))≠0:=by
    have T:(1:ℚ)≤D:=by exact_mod_cast D0
    exact mul_ne_zero (by positivity) (by linarith)
  apply (eq_div_iff P).2
  rw [mul_comm];exact ratio_two hz M D

theorem base {z:ℚ} (hz:0<z) (M D:ℕ):
    deficit z M D 0=(-1:ℚ)^D*((2*D).factorial:ℚ)/(poch z D)^2:=by
  unfold deficit
  rw [ite_eq_left (by omega),Nat.sub_zero,MellinOddKKLowestWaveTopMark.top_delta hz]

#print axioms ratio_one
#print axioms ratio_two_div
end
end AdS4CFT3.MellinOddKKNewtonTopThreeRatios
