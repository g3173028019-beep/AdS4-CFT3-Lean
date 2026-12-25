import AdS4CFT3.MellinOddKKContiguousTerminatingBeta
/-!
# Exact contiguous radial contraction for the next-lowest physical wave

The shifted numerator in the second beta moment is lower by
one than the lowest-wave balanced case. Its contiguous
difference produces a second terminating balanced series at
one degree lower, with both denominator parameters raised.
Both are evaluated by the established physical beta
Saalschuetz identity, including all finite nonzero conditions.
-/
namespace AdS4CFT3.MellinOddKKPhysicalContiguousRadialRatio
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (reflected positive)
open MellinOddKKContiguousTerminatingBeta (series beta)
noncomputable section

def baseRatio (A:ℚ) (J d:ℕ):ℚ:=
  poch A d/poch (1/2) d*(poch (A+J-d) d/poch (J+1/2-d) d)

def tailRatio (A:ℚ) (J d:ℕ):ℚ:=
  poch (A+1) d/poch (1/2) d*(poch (A+J-d) d/poch (J-1/2-d) d)

theorem base {A:ℚ} (hA:1/2<A) (J d:ℕ) (H:2*d≤J):
    series (A-1/2) (1/2-A-J) (1/2-d) (1/2-J) d=baseRatio A J d:=by
  rw [show (1/2:ℚ)-d=(A-1/2)+(1-A-d) by ring,
    show (1/2:ℚ)-J=(1/2-A-J)+A by ring,beta]
  exact MellinOddKKBalancedBetaSaalschuetz.physical_ratio hA J d H

theorem tail {A:ℚ} (hA:1/2<A) (J d:ℕ) (H:2*(d+1)≤J):
    series (A+1/2) (1/2-A-J) (1/2-d) (3/2-J) d=tailRatio A J d:=by
  have J0:(2:ℚ)*(d+1)≤J:=by exact_mod_cast H
  have P:poch (1/2-d) d≠0:=by
    rw [show (1/2:ℚ)-d=1-1/2-d by ring,reflected];exact mul_ne_zero (by positivity) (positive (by norm_num) _).ne'
  have Q:poch (3/2-J) d≠0:=by
    rw [show (3/2:ℚ)-J=1-(J-1/2-d)-d by ring,reflected]
    exact mul_ne_zero (by positivity) (positive (by linarith [Nat.cast_nonneg (α:=ℚ) d]) _).ne'
  have W:1-(-A-d)-d=A+1:=by ring
  have U:(A+1/2)+(-A-d)=1/2-d:=by ring
  have V:(1/2-A-J)+(A+1)=3/2-J:=by ring
  have R:=MellinOddKKBalancedBetaSaalschuetz.exact
    (u:=A+1/2) (v:=-A-d) (b:=1/2-A-J) d (by rw [U];exact P) (by rw [W,V];exact Q)
  rw [W,U,V] at R
  rw [←U,←V,beta,R]
  unfold tailRatio
  rw [show -A-(d:ℚ)=1-(A+1)-d by ring,reflected,
    show (1/2:ℚ)-d=1-1/2-d by ring,reflected,
    show 3/2-J-(A+1/2)=1-(A+J-d)-d by ring,reflected,
    show (3/2:ℚ)-J=1-(J-1/2-d)-d by ring,reflected]
  have S:(-1:ℚ)^d≠0:=by positivity
  field_simp [S] <;> ring

def shiftedRatio (A:ℚ) (J d:ℕ):ℚ:=
  baseRatio A J d+
    if d=0 then 0 else (d:ℚ)*(A-1/2)/((1/2-d)*(1/2-J))*tailRatio A J (d-1)

theorem actual {A:ℚ} (hA:1/2<A) (J d:ℕ) (H:2*d≤J):
    series (A-1/2) (-1/2-A-J) (1/2-d) (1/2-J) d=shiftedRatio A J d:=by
  cases d with
  | zero=>norm_num [series,shiftedRatio,baseRatio,poch]
  | succ d=>
    rw [show -1/2-A-(J:ℚ)=(1/2-A-J)-1 by ring,
      MellinOddKKContiguousTerminatingBeta.shift,base hA J (d+1) H]
    rw [show A-1/2+1=A+1/2 by ring,
      show 1/2-((d+1:ℕ):ℚ)+1=1/2-d by push_cast;ring,
      show 1/2-(J:ℚ)+1=3/2-J by ring,tail hA J d H]
    unfold shiftedRatio
    rw [ite_eq_right (by omega),Nat.succ_sub_one]

#print axioms actual
end
end AdS4CFT3.MellinOddKKPhysicalContiguousRadialRatio
