import AdS4CFT3.MellinOddKKSameSpinTopRoot
import AdS4CFT3.MellinOddKKSecondRadialObservation
/-!
# Same-spin d=2 coefficient via the top-root extraction

At J≥4 the root is 1−2A−2J. Only the outer five quartic
markers contribute. Their exact ratio simplifies to one rational
function, which combines with the proven clipped absolute
normalizer and the short Pochhammer endpoint factor. The
result is the true highest even wave, without imposing a
candidate spectrum or rechecking lower Taylor points.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialHighestWave
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKSameSpinTopRoot (topMark endpoint)
open MellinOddKKMarkedShellTopRoot (numerator node)
open MellinOddKKCollinearTopRoot (point)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKSecondRadialMarkedCoefficients (jzero jone jtwo jthree jfour)
open MellinOddKKSecondRadialObservation (N)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

def highMark (A J:ℚ):ℚ:=
  (A+J)*(2*A+J)*(A+J+1)*(2*A+J-1)*(2*A+J+1)*(2*A+J+2)/
    (4*A^2*(A+1)^2*(2*A+2*J-1)*(2*A+2*J+1))

def highest (A J:ℚ):ℚ:=
  (A+J)^2*(2*A+J)*(A+J+1)^2*(2*A+J-1)*(2*A+J+1)*(2*A+J+2)/
    (8*(2*A+2*J-1)*(2*A+2*J+1)^2*(2*A+2*J+3)*(4*A+2*J-1)*(4*A+2*J+1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem mark_exact {A:ℚ} (hA:1/2<A) (j:ℕ) (hj:2≤j):
    topMark A (2*j) 2=highMark A (2*j:ℕ):=by
  let J:=2*j;let s:=J-4
  have J0:4≤J:=by unfold J;omega
  have A0:0<A:=by linarith
  have Jr:(4:ℚ)≤J:=by exact_mod_cast J0
  have S:(s:ℚ)=(J:ℚ)-4:=by unfold s;rw [Nat.cast_sub J0];norm_num
  have E:(-1:ℚ)^J=1:=by unfold J;rw [pow_mul];norm_num
  change topMark A J 2=highMark A J
  unfold topMark numerator
  rw [show 2*2=4 by decide,min_eq_right J0,E,one_mul,show J-4=s by rfl]
  have H0:J-0-s=4:=by unfold s;omega
  have H1:J-1-s=3:=by unfold s;omega
  have H2:J-2-s=2:=by unfold s;omega
  have H3:J-3-s=1:=by unfold s;omega
  have H4:J-4-s=0:=by unfold s;omega
  have H5:J-s=4:=by unfold s;omega
  have X0:node (A+2) s J=1-2*A-2*J:=by
    unfold node point;rw [H5,S];norm_num;ring
  have P0:A+2+s+node (A+2) s J= -A-J-1:=by rw [S,X0];ring
  simp only [show 4+1=5 by decide,sum_range_succ,sum_range_zero,zero_add]
  rw [jzero A0,jone A0,jtwo A0 J (by omega),jthree A0 J (by omega),jfour A0 J J0,
    H0,H1,H2,H3,H4,H5]
  norm_num only [Nat.cast_ofNat]
  rw [P0,X0]
  unfold highMark
  norm_num [descPochhammer_succ_eval,poch]
  have d1:1-2*A-2*J≠0:=by linarith
  have d2:1-2*A-2*J-1≠0:=by linarith
  have d3:1-2*A-2*J-2≠0:=by linarith
  have d4:1-2*A-2*J-3≠0:=by linarith
  have d5:2*A+2*J-1≠0:=by linarith
  have d6:2*A+2*J+1≠0:=by linarith
  have a1:A+1≠0:=by linarith
  field_simp (disch:=first | positivity | linarith) [d1,d2,d3,d4,d5,d6,a1,A0.ne'] <;> ring

theorem endpoint_exact {A:ℚ} (hA:1/2<A) {J:ℕ} (hJ:4≤J):
    endpoint A J 2=poch (A+J-2) 4/(256*poch (A+J-2+1/2) 4):=by
  unfold endpoint
  dsimp only
  rw [show 2*2=4 by decide,show J-(J-4)=4 by omega,Nat.cast_sub hJ]
  norm_num only [Nat.cast_ofNat]
  rw [show A+2+((J:ℚ)-4)=A+J-2 by ring,MellinOddKKCollinearDirectIncoming.duplicate (A+(J:ℚ)-2) 4]
  have K:(4:ℚ)≤J:=by exact_mod_cast hJ
  have H:poch (A+J-2) 4≠0:=(positive (by linarith) _).ne'
  norm_num only [show (4:ℚ)^4=256 by norm_num]
  field_simp [H] <;> ring

set_option maxHeartbeats 4000000 in
theorem product {A:ℚ} (hA:1/2<A) (j:ℕ) (hj:2≤j):
    clipped A (2*j) 2*endpoint A (2*j) 2*topMark A (2*j) 2=highest A (2*j:ℕ):=by
  let J:=2*j
  have J0:4≤J:=by unfold J;omega
  have Jr:(4:ℚ)≤J:=by exact_mod_cast J0
  have A0:0<A:=by linarith
  rw [MellinOddKKSecondRadialObservation.norm_exact hA J0,endpoint_exact hA J0,mark_exact hA j hj]
  change N A J*(poch (A+J-2) 4/(256*poch (A+J-2+1/2) 4))*highMark A J=highest A J
  unfold N highMark highest
  norm_num [poch]
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem actual (p i j:ℕ) (hp:1<(p:ℚ)) (hj:2≤j):
    transfer p i (2*j) 2 (2*j)=head₀ p i (2*j)*highest (a₀ p+i) (2*j:ℕ):=by
  rw [MellinOddKKSameSpinTopRoot.actual p i j 2 hp]
  let A:=a₀ (p:ℚ)+i
  have E:((↑((p:ℤ)+4+2*i):ℚ)/2)=A:=by unfold A a₀;push_cast;ring
  rw [E]
  have hA:1/2<A:=by unfold A a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]
  rw [show head₀ p i (2*j)*clipped A (2*j) 2*endpoint A (2*j) 2*topMark A (2*j) 2=
     head₀ p i (2*j)*(clipped A (2*j) 2*endpoint A (2*j) 2*topMark A (2*j) 2) by ring,
     product hA j hj]

#print axioms product
#print axioms actual
end
end AdS4CFT3.MellinOddKKSecondRadialHighestWave
