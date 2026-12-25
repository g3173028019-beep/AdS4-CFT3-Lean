import AdS4CFT3.MellinOddKKPhysicalContiguousRadialRatio
/-!
# All balanced tails of the physical finite radial contraction

The k-th contiguous shift decreases the terminating degree by k
and raises the first numerator and both denominator parameters by
k simultaneously. The inherited physical beta balance is exact
for every k≤d. This is not a continuation from particular low
spins, and positivity of all reflected ladders is explicit.
-/
namespace AdS4CFT3.MellinOddKKGeneralBalancedRadialTail
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive reflected)
open MellinOddKKContiguousTerminatingBeta (series beta)
noncomputable section

def closed (A:ℚ) (J d k:ℕ):ℚ:=
  poch (A+k) (d-k)/poch (1/2) (d-k)*
    (poch (A+J-d+k) (d-k)/poch (J+1/2-d) (d-k))

theorem exact {A:ℚ} (hA:1/2<A) (J d k:ℕ) (H:2*d≤J) (K:k≤d):
    series (A-1/2+k) (1/2-A-J) (1/2-d+k) (1/2-J+k) (d-k)=closed A J d k:=by
  let n:=d-k
  let u:ℚ:=A-1/2+k
  let b:ℚ:=1/2-A-J
  let v:ℚ:=1-A-d
  have N:((n:ℕ):ℚ)=d-k:=by unfold n;rw [Nat.cast_sub K]
  have J0:(2:ℚ)*d≤J:=by exact_mod_cast H
  have B:0<(J:ℚ)+1/2-d:=by linarith [Nat.cast_nonneg (α:=ℚ) d]
  have UV:u+v=1/2-d+k:=by unfold u v;ring
  have W:1-v-(n:ℚ)=A+k:=by unfold v;rw [N];ring
  have BW:b+(1-v-n)=1/2-J+k:=by rw [W];unfold b;ring
  have U':u+v=1-(1/2:ℚ)-n:=by rw [UV,N];ring
  have V':b+(1-v-n)=1-((J:ℚ)+1/2-d)-n:=by rw [BW,N];ring
  have H1:poch (u+v) n≠0:=by rw [U',reflected];exact mul_ne_zero (by positivity) (positive (by norm_num) _).ne'
  have H2:poch (b+(1-v-n)) n≠0:=by rw [V',reflected];exact mul_ne_zero (by positivity) (positive B _).ne'
  change series u b (1/2-d+k) (1/2-J+k) n=closed A J d k
  rw [←UV,←BW,beta,MellinOddKKBalancedBetaSaalschuetz.exact n H1 H2]
  unfold closed
  change poch v n/poch (u+v) n*(poch (b+(1-v-n)-u) n/poch (b+(1-v-n)) n)=_
  have V:v=1-(A+k)-n:=by unfold v;rw [N];ring
  have B':b+(1-v-n)-u=1-(A+J-d+k)-n:=by rw [BW,N];unfold u;ring
  rw [B',V',U',V,reflected,reflected,reflected,reflected]
  have S:(-1:ℚ)^n≠0:=by positivity
  have P:poch (1/2) n≠0:=(positive (by norm_num) _).ne'
  have Q:poch (J+1/2-d) n≠0:=(positive B _).ne'
  change _=poch (A+k) n/poch (1/2) n*(poch (A+J-d+k) n/poch (J+1/2-d) n)
  field_simp [S,P,Q] <;> ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKGeneralBalancedRadialTail
