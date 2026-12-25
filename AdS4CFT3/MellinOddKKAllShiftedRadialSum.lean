import AdS4CFT3.MellinOddKKAllContiguousBeta
import AdS4CFT3.MellinOddKKGeneralBalancedRadialTail
import AdS4CFT3.MellinOddKKLowestWaveBalancedRadialSum
/-!
# All integral companion shifts of the original balanced radial kernel

For arbitrary regular spin and radial depth, replace the original
complementary endpoint by the endpoint raised by an arbitrary
nonnegative integer h. The resulting true radial convolution is
evaluated by at most h+1 balanced closed tails. Large h is
automatically clipped at the original radial degree. This gives
an analytic (rather than a tabulated charge/spin) evaluation for
the shifted companion sums required by the interior Ward waves.
-/
namespace AdS4CFT3.MellinOddKKAllShiftedRadialSum
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive reflected)
open MellinOddKKBalancedBetaSaalschuetz (complementary)
open MellinOddKKBalancedBetaAdmissible (below_nonzero)
open MellinOddKKContiguousTerminatingBeta (series)
open MellinOddKKLowestWaveBalancedRadialSum (parameter)
open MellinOddKKAllContiguousBeta (factor above)
open MellinOddKKGeneralBalancedRadialTail (closed)
noncomputable section

def term (A:ℚ) (J d h r:ℕ):ℚ:=
  (d.choose r:ℚ)*poch (1/2) (d-r)*poch (parameter J d) (d-r)*
    poch (A-1/2) r*poch (A+J+1/2+h-r) r

def base (A:ℚ) (J d:ℕ):ℚ:=poch (1/2) d*poch (parameter J d) d

theorem factorization {A:ℚ} (hA:1/2<A) (J d h:ℕ) (H:2*d≤J):
    (∑r∈range (d+1),term A J d h r)=
      base A J d*series (A-1/2) (1/2-A-J-h) (1/2-d) (1/2-J) d:=by
  let b:=parameter J d
  have J0:(2:ℚ)*d≤J:=by exact_mod_cast H
  have bp:0<b:=by unfold b parameter;linarith [Nat.cast_nonneg (α:=ℚ) d]
  have B0:poch b d≠0:=(positive bp _).ne'
  have P0:poch (1/2) d≠0:=(positive (by norm_num) _).ne'
  have U:poch (1/2-d) d≠0:=by rw [show (1/2:ℚ)-d=1-1/2-d by ring,reflected];exact mul_ne_zero (by positivity) P0
  have V:poch (1/2-J) d≠0:=by
    rw [show (1/2:ℚ)-J=1-b-d by unfold b parameter;ring,reflected]
    exact mul_ne_zero (by positivity) B0
  unfold series base
  rw [mul_sum]
  apply sum_congr rfl;intro r hr
  have R:r≤d:=by have:=mem_range.mp hr;omega
  have D1:poch (1/2-d) r≠0:=below_nonzero U R
  have D2:poch (1/2-J) r≠0:=below_nonzero V R
  have X:poch (1/2) (d-r)=(-1:ℚ)^r*poch (1/2) d/poch (1/2-d) r:=by
    apply (eq_div_iff D1).2
    have T:=complementary (1/2:ℚ) d r R
    rw [show 1-(1/2:ℚ)-d=1/2-d by ring] at T;exact T
  have Y:poch b (d-r)=(-1:ℚ)^r*poch b d/poch (1/2-J) r:=by
    apply (eq_div_iff D2).2
    have T:=complementary b d r R
    rw [show 1-b-d=1/2-J by unfold b parameter;ring] at T;exact T
  have Z:poch (1/2-A-J-h) r=(-1:ℚ)^r*poch (A+J+1/2+h-r) r:=by
    rw [show 1/2-A-J-h=1-(A+J+1/2+h-r)-r by ring,reflected]
  have P:(-1:ℚ)^r*(-1)^r=1:=by rw [←mul_pow];norm_num
  unfold term
  rw [X,Y,Z]
  field_simp [D1,D2] <;> ring

theorem exact {A:ℚ} (hA:1/2<A) (J d h:ℕ) (H:2*d≤J):
    (∑r∈range (d+1),term A J d h r)=
      base A J d*∑t∈range (h+1),(h.choose t:ℚ)*
        factor (A-1/2) (1/2-d) (1/2-J) d t*closed A J d t:=by
  rw [factorization hA J d h H,MellinOddKKAllContiguousBeta.exact_shift]
  congr 1
  apply sum_congr rfl
  intro t _
  by_cases T:t≤d
  · rw [MellinOddKKGeneralBalancedRadialTail.exact hA J d t H T]
  · rw [above _ _ _ _ _ (by omega)]
    ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKAllShiftedRadialSum
