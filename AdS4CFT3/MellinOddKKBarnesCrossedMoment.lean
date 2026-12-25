import AdS4CFT3.MellinOddKKLeadingWardCrossing
import AdS4CFT3.MellinOddKKRegularChargeContinuation
import Mathlib.Algebra.Group.ForwardDiff
/-!
# Reflection of the true angular Barnes moment at general radial depth

At α=a₀(p)+q the moment of the k-th rising angular monomial has an
exact terminating Pfaff transform. The crossed answer is symmetric
in the two polynomial degrees after restoring the n! source convention.
A finite-difference proof keeps the physical external poles explicit;
there is no receipt at a special integer charge or angular order.
-/
namespace AdS4CFT3.MellinOddKKBarnesCrossedMoment
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKRegularChargeContinuation (rising_pos)
open MellinOddKKLeadingWardCrossing (chain w)
open MellinOddKKLeadingBarnesSource (reflect)
open MellinOddKKChargeReadout (moment₀)

/-- Successive forward differences shift just the total-charge pole. -/
def h (a:ℚ) (k r j:ℕ):ℚ:=poch (a+k) j/poch (2*a+k+r) j

theorem first (x:ℚ) (j:ℕ):poch x (j+1)=x*poch (x+1) j:=by
  rw [Nat.add_comm j 1,chain];norm_num [poch]
-- The left side of the contiguous identity is evaluated before forming
-- higher differences, so no formal series interchange is involved.
theorem difference {a:ℚ} (positive:0<a) (k r:ℕ):
    fwdDiff (1:ℕ) (h a k r)=(-(a+r)/(2*a+k+r)) • h a k (r+1):=by
  funext j
  let B:ℚ:=2*a+k+r
  have pb:0<B:=by dsimp [B];positivity
  have q:=first B j
  rw [poch] at q
  change ((a+k+j)*poch (a+k) j)/((B+j)*poch B j) - poch (a+k) j/poch B j=
    (-(a+r)/B)*(poch (a+k) j/poch (2*a+k+((r+1:ℕ):ℚ)) j)
  rw [show 2*a+k+((r+1:ℕ):ℚ)=B+1 by dsimp [B];push_cast;ring]
  calc
    _=(-(a+r)*poch (a+k) j)/((B+j)*poch B j):=by
      field_simp [(rising_pos j pb).ne',(show 0<B+j by positivity).ne']
      dsimp [B];ring
    _=_:=by rw [q];simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring

theorem iterated {a:ℚ} (positive:0<a) (k n:ℕ):
    (fwdDiff (1:ℕ))^[n] (h a k 0)=
      (((-1:ℚ)^n)*poch a n/poch (2*a+k) n) • h a k n:=by
  induction n with
  | zero=>simp [poch]
  | succ n ih=>
    rw [Function.iterate_succ_apply',ih,fwdDiff_const_smul,difference positive,smul_smul,pow_succ,poch,poch]
    congr 1
    field_simp [(rising_pos n (show 0<2*a+k by positivity)).ne',(show 0<2*a+k+n by positivity).ne'] <;> ring

theorem signed (n i:ℕ) (le:i≤n):(-1:ℚ)^i=(-1)^n*(-1)^(n-i):=by
  conv_rhs=>lhs;rw [←Nat.add_sub_of_le le,pow_add]
  rw [mul_assoc,←mul_pow];simp
theorem alternating {a:ℚ} (positive:0<a) (k n:ℕ):
    (∑j∈range (n+1),(-1:ℚ)^j*(n.choose j:ℚ)*h a k 0 j)=poch a n/poch (2*a+k) n:=by
  have T:=congrFun (iterated positive k n) 0
  rw [fwdDiff_iter_eq_sum_shift] at T
  simp only [nsmul_one,zero_add,Pi.smul_apply,smul_eq_mul,h,poch,Nat.cast_zero,add_zero,
    div_one,mul_one,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast] at T
  calc
    _=(-1:ℚ)^n*(∑j∈range (n+1),(-1:ℚ)^(n-j)*(n.choose j:ℚ)*h a k 0 j):=by
      rw [mul_sum];apply sum_congr rfl;intro j hj;rw [signed n j (by have:=mem_range.mp hj;omega)];ring
    _=_:=by
      simp only [h,Nat.cast_zero,add_zero];rw [T]
      have E:(-1:ℚ)^n*(-1)^n=1:=by rw [←mul_pow];norm_num
      linear_combination (poch a n/poch (2*a+k) n)*E

def crossed (a:ℚ) (n k:ℕ):ℚ:=poch a n^2*poch a k^2/(poch (2*a) (n+k)*(n.factorial:ℚ))
def common (a:ℚ) (n k:ℕ):ℚ:=poch a n*poch a k^2/(poch (2*a) k*(n.factorial:ℚ))

theorem column {a:ℚ} (positive:0<a) (n k j:ℕ) (le:j≤n):
    w a n j*moment₀ a j k=common a n k*((-1:ℚ)^j*(n.choose j:ℚ)*h a k 0 j):=by
  have cut:=chain a j (n-j);rw [Nat.add_sub_of_le le] at cut
  unfold w moment₀ common h
  rw [Nat.add_comm j k,chain a k j,chain (2*a) k j,cut,Nat.cast_choose ℚ le]
  simp only [Nat.cast_zero,add_zero]
  field_simp [(rising_pos k (show 0<2*a by positivity)).ne',
    (rising_pos j (show 0<2*a+k by positivity)).ne'] <;> ring

theorem true_reflection {a:ℚ} (positive:0<a) (n k:ℕ):
    reflect a (fun j=>moment₀ a j k) n=crossed a n k:=by
  change (∑j∈range (n+1),w a n j*moment₀ a j k)=_
  rw [sum_congr rfl (fun j hj=>column positive n k j (by have:=mem_range.mp hj;omega)),
    ←mul_sum,alternating positive]
  unfold crossed common
  rw [Nat.add_comm n k,chain (2*a) k n]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring

theorem reciprocity {a:ℚ} (positive:0<a) (n k:ℕ):
    (n.factorial:ℚ)*reflect a (fun j=>moment₀ a j k) n=
      (k.factorial:ℚ)*reflect a (fun j=>moment₀ a j n) k:=by
  rw [true_reflection positive,true_reflection positive]
  unfold crossed;rw [Nat.add_comm n k]
  field_simp [(rising_pos (k+n) (show 0<2*a by positivity)).ne'] <;> ring
#print axioms true_reflection
#print axioms reciprocity
end AdS4CFT3.MellinOddKKBarnesCrossedMoment
