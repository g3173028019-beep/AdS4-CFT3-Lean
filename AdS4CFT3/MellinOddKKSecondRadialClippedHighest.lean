import AdS4CFT3.MellinOddKKSecondRadialHighestWave
/-!
# Clipped d=2 highest-wave readout at J=0 and J=2

The apparent high-spin closed function also applies at the two
clipped endpoints, but the radial normalizer and the marked
degree differ. The original same-spin root extraction handles
both independently, without extending a rational fit below its
certified support.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialClippedHighest
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSameSpinTopRoot (topMark endpoint)
open MellinOddKKMarkedShellTopRoot (numerator node)
open MellinOddKKCollinearTopRoot (point)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKSecondRadialMarkedCoefficients (jzero jone jtwo)
open MellinOddKKClippedRadialNormalizer (clipped rawZero)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

theorem scalar {A:ℚ} (hA:1/2<A):
    clipped A 0 2*endpoint A 0 2*topMark A 0 2=highest A 0:=by
  have A0:0<A:=by linarith
  unfold clipped
  rw [ite_eq_right (by decide)]
  unfold rawZero endpoint topMark numerator
  simp only [show (0:ℕ)-2*2=0 by decide,show min 0 (2*2)=0 by decide,show (0:ℕ)+1=1 by decide,Finset.range_one,Finset.sum_singleton,show (0:ℕ)-0=0 by decide,
    Nat.cast_zero,add_zero,Nat.cast_ofNat,Finset.sum_range_one,pow_zero,one_mul,descPochhammer_zero,eval_one,poch,mul_one,div_one]
  rw [jzero A0]
  unfold highest
  norm_num [poch]
  field_simp (disch:=first | positivity | linarith) <;> ring

set_option maxHeartbeats 3000000 in
theorem two {A:ℚ} (hA:1/2<A):
    clipped A 2 2*endpoint A 2 2*topMark A 2 2=highest A 2:=by
  have A0:0<A:=by linarith
  unfold clipped
  rw [ite_eq_right (by decide)]
  unfold rawZero endpoint topMark numerator
  dsimp only
  have X:node (A+2) 0 2=-2*A-5:=by unfold node point;norm_num;ring
  norm_num only [show (2:ℕ)-2*2=0 by decide,show min 2 (2*2)=2 by decide,
    show (2:ℕ)-0=2 by decide,show (2:ℕ)-1=1 by decide,show (2:ℕ)-2=0 by decide,
    Nat.cast_zero,Nat.cast_ofNat,add_zero,sub_zero,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rw [jzero A0,jone A0,jtwo A0 2 (by decide),X]
  unfold highest
  norm_num [descPochhammer_succ_eval,poch]
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem product {A:ℚ} (hA:1/2<A) (j:ℕ):
    clipped A (2*j) 2*endpoint A (2*j) 2*topMark A (2*j) 2=highest A (2*j:ℕ):=by
  by_cases H:2≤j
  · exact MellinOddKKSecondRadialHighestWave.product hA j H
  · have E:j=0∨j=1:=by omega
    rcases E with rfl|rfl
    · exact scalar hA
    · exact two hA

theorem actual (p i j:ℕ) (hp:1<(p:ℚ)):
    transfer p i (2*j) 2 (2*j)=head₀ p i (2*j)*highest (a₀ p+i) (2*j:ℕ):=by
  rw [MellinOddKKSameSpinTopRoot.actual p i j 2 hp]
  let A:=a₀ (p:ℚ)+i
  have E:((↑((p:ℤ)+4+2*i):ℚ)/2)=A:=by unfold A a₀;push_cast;ring
  rw [E]
  have A0:1/2<A:=by unfold A a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]
  rw [show head₀ p i (2*j)*clipped A (2*j) 2*endpoint A (2*j) 2*topMark A (2*j) 2=
      head₀ p i (2*j)*(clipped A (2*j) 2*endpoint A (2*j) 2*topMark A (2*j) 2) by ring,product A0 j]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSecondRadialClippedHighest
