import AdS4CFT3.MellinOddKKAllDepthShortPhysicalTransfer
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellCommon
/-!
# Rational continuation of regular-spin physical angular marks

At a fixed true radial depth and displacement the spin-length
Newton mark is a polynomial/rational function of the incoming
spin itself. Its degree-limited finite difference is preserved
and the ordinary binomial factor is represented by a falling
product. The actual short beta tilt is used at its true discrete
degree. This defines a genuine symbolic spin expression,
with proved restriction to every regular physical integer
spin; clipped cases retain the preceding exact separate path.
-/
namespace AdS4CFT3.MellinOddKKRegularSpinRationalMarks
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKDescendantColumnProfile (profile)
open MellinOddKKFourthRadialChargeThreeShellCommon (desc_cast)
open MellinOddKKAllShiftedBetaTilt (short)
open MellinOddKKAllClippedMarkDifference (clippedMark)
open MellinOddKKAllDepthShortPhysicalTransfer (observation row)
open MellinOddKKFiniteEnvelopeInverse (inverse)
noncomputable section

def fall (J:ℚ) (j:ℕ):ℚ:=∏i∈range j,(J-(i:ℚ))

theorem fall_exact {M j:ℕ} (H:j≤M):fall M j=(M.descFactorial j:ℚ):=
  (desc_cast H).symm

theorem choose_exact {M j:ℕ} (H:j≤M):(M.choose j:ℚ)=fall M j/j.factorial:=by
  rw [fall_exact H]
  apply (eq_div_iff (by positivity:((j.factorial:ℕ):ℚ)≠0)).2
  exact_mod_cast (show M.choose j*j.factorial=M.descFactorial j by
    rw [Nat.mul_comm,Nat.descFactorial_eq_factorial_mul_choose])

def column (z M:ℚ) (D k:ℕ):ℚ:=poch (z+k) D*poch (z+M-k) D/(poch z D)^2

def markedCoeff (z M:ℚ) (D j:ℕ):ℚ:=
    fall M j/j.factorial*∑k∈range (j+1),(-1:ℚ)^(j-k)*(j.choose k:ℚ)*column z M D k

theorem coeff_exact (z:ℚ) (M D j:ℕ) (H:j≤M):coeff M D j z=markedCoeff z M D j:=by
  unfold coeff markedCoeff delta column profile
  rw [choose_exact H]

def mark (z M:ℚ) (D x h:ℕ):ℚ:=
    let a:=z+M-D;let j:=2*D-h
    markedCoeff z M D j*(x.descFactorial h:ℚ)/poch (2*a+x) h*
      short (z-1/2) (a+h) j (x-h)

theorem mark_exact (z:ℚ) (M D x h:ℕ) (H:2*D≤M) (T:h≤2*D):
    clippedMark z M D x h=mark z M D x h:=by
  unfold clippedMark mark
  dsimp only
  rw [min_eq_right H,coeff_exact z M D (2*D-h) (by omega),Nat.cast_sub H]
  push_cast
  rw [show z+(D:ℚ)+((M:ℚ)-2*D)=z+M-D by ring]

def obs (z M:ℚ) (D x:ℕ):ℚ:=
    ∑u∈range (min x (2*D)+1),mark z M D x (2*D-(2*D-x+u))

theorem obs_exact (z:ℚ) (M D x:ℕ) (H:2*D≤M):
    observation z M D x=obs z M D x:=by
  unfold observation obs
  rw [min_eq_right H]
  apply sum_congr rfl
  intro u _
  exact mark_exact z M D x _ H (by omega)

def scalar (a:ℚ) (N:ℕ):ℚ:=
    poch a N^2/((N.factorial:ℚ)*poch (2*a) (2*N-1))

def rowRational (z M:ℚ) (D k:ℕ):ℚ:=
  let N:=2*(D-k)
  if N=0 then obs z M D 0 else
    scalar (z+M-D) N*∑x∈range (N+1),(-1:ℚ)^(N-x)*(N.choose x:ℚ)*
      poch (2*(z+M-D)+x) (N-1)*obs z M D x

theorem row_exact (z:ℚ) (M D k:ℕ) (H:2*D≤M) (K:k≤D):
    row z M D (M-2*k)=rowRational z M D k:=by
  have C:2*k≤M:=by omega
  have E:M-2*k-(M-2*D)=2*(D-k):=by omega
  unfold row inverse rowRational
  dsimp only
  rw [ite_eq_right (by omega:¬M-2*k<M-2*D),E]
  simp only [obs_exact z M D _ H]
  rw [Nat.cast_sub H]
  push_cast
  rw [show z+(D:ℚ)+((M:ℚ)-2*D)=z+M-D by ring]
  unfold MellinOddKKClosedCollinearInverse.scalar scalar
  rw [Nat.cast_sub H]
  push_cast
  rw [show z+(D:ℚ)+((M:ℚ)-2*D)=z+M-D by ring]

#print axioms row_exact
end
end AdS4CFT3.MellinOddKKRegularSpinRationalMarks
