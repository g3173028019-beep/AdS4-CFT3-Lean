import AdS4CFT3.MellinOddKKGeneralBalancedRadialTail
import AdS4CFT3.MellinOddKKSecondContiguousBeta
import AdS4CFT3.MellinOddKKLowestWaveBalancedRadialSum
/-!
# Exact twice-shifted physical finite radial contraction

The third-lowest normalized physical shell introduces
a complementary ladder shifted by two. Its original radial
binomial sum is evaluated using the contiguous terminating
beta identity, preserving the original signed finite support.
No old Ward numerical table is needed.
-/
namespace AdS4CFT3.MellinOddKKDoubleShiftedRadialSum
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive reflected)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKBalancedBetaSaalschuetz (complementary)
open MellinOddKKBalancedBetaAdmissible (below_nonzero)
open MellinOddKKContiguousTerminatingBeta (series)
open MellinOddKKPhysicalContiguousRadialRatio (shiftedRatio)
open MellinOddKKLowestWaveBalancedRadialSum (parameter)
noncomputable section

def term (A:ℚ) (J d r:ℕ):ℚ:=
  (d.choose r:ℚ)*poch (1/2) (d-r)*poch (parameter J d) (d-r)*
    poch (A-1/2) r*poch (A+J+5/2-r) r

theorem factorization {A:ℚ} (hA:1/2<A) (J d:ℕ) (H:2*d≤J):
    (∑r∈range (d+1),term A J d r)=
      poch (1/2) d*poch (parameter J d) d*
        series (A-1/2) (-3/2-A-J) (1/2-d) (1/2-J) d:=by
  let b:=parameter J d
  have J0:(2:ℚ)*d≤J:=by exact_mod_cast H
  have bp:0<b:=by unfold b parameter;linarith [Nat.cast_nonneg (α:=ℚ) d]
  have B0:poch b d≠0:=(positive bp _).ne'
  have P0:poch (1/2) d≠0:=(positive (by norm_num) _).ne'
  have U:poch (1/2-d) d≠0:=by rw [show (1/2:ℚ)-d=1-1/2-d by ring,reflected];exact mul_ne_zero (by positivity) P0
  have V:poch (1/2-J) d≠0:=by
    rw [show (1/2:ℚ)-J=1-b-d by unfold b parameter;ring,reflected]
    exact mul_ne_zero (by positivity) B0
  unfold series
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
  have Z:poch (-3/2-A-J) r=(-1:ℚ)^r*poch (A+J+5/2-r) r:=by
    rw [show -3/2-A-J=1-(A+J+5/2-r)-r by ring,reflected]
  have P:(-1:ℚ)^r*(-1)^r=1:=by rw [←mul_pow];norm_num
  unfold term
  rw [X,Y,Z]
  field_simp [D1,D2] <;> ring


open MellinOddKKGeneralBalancedRadialTail (closed)

def doubleRatio (A:ℚ) (J e:ℕ):ℚ:=
  closed A J e 0+
    (2*(e:ℚ)*(A-1/2)/((1/2-e)*(1/2-J)))*closed A J e 1+
    ((e:ℚ)*(e-1)*(A-1/2)*(A+1/2)/
      ((1/2-e)*(1/2-J)*(3/2-e)*(3/2-J)))*closed A J e 2

theorem ratio_exact {A:ℚ} (hA:1/2<A) (J e:ℕ) (H:2*e≤J):
    series (A-1/2) (-3/2-A-J) (1/2-e) (1/2-J) e=doubleRatio A J e:=by
  cases e with
  | zero=>norm_num [series,doubleRatio,closed,poch]
  | succ e=>
    cases e with
    | zero=>
      have F:=MellinOddKKSecondContiguousBeta.one (A-1/2) (1/2-A-J) (1/2-1) (1/2-J)
      rw [show (1/2-A-(J:ℚ))-2=-3/2-A-J by ring] at F
      rw [show ((1:ℕ):ℚ)=1 by norm_num]
      rw [F]
      have B:=MellinOddKKGeneralBalancedRadialTail.exact hA J 1 0 H (by omega)
      norm_num at B ⊢
      rw [B]
      unfold doubleRatio closed
      norm_num [poch]
    | succ e=>
      let d:=e+2
      change series (A-1/2) (-3/2-A-J) (1/2-d) (1/2-J) d=doubleRatio A J d
      have E:=MellinOddKKSecondContiguousBeta.exact (A-1/2) (1/2-A-J) (1/2-d) (1/2-J) e
      rw [show (1/2-A-(J:ℚ))-2=-3/2-A-J by ring] at E
      change series (A-1/2) (-3/2-A-J) (1/2-d) (1/2-J) d=_ at E
      rw [E]
      have T0:=MellinOddKKGeneralBalancedRadialTail.exact hA J d 0 (by exact H) (by omega)
      have T1:=MellinOddKKGeneralBalancedRadialTail.exact hA J d 1 (by exact H) (by unfold d;omega)
      have T2:=MellinOddKKGeneralBalancedRadialTail.exact hA J d 2 (by exact H) (by unfold d;omega)
      simp only [Nat.cast_zero,add_zero,Nat.sub_zero] at T0
      rw [show d-1=e+1 by unfold d;omega,Nat.cast_one] at T1
      rw [show d-2=e by unfold d;omega,Nat.cast_ofNat] at T2
      rw [show A-1/2+1=A+1/2 by ring] at T1
      rw [show (1/2:ℚ)-d+1=3/2-d by ring,show (1/2:ℚ)-J+1=3/2-J by ring] at T1 ⊢
      rw [show (1/2:ℚ)-d+2=5/2-d by ring,show (1/2:ℚ)-J+2=5/2-J by ring] at T2 ⊢
      rw [show A-1/2+1=A+1/2 by ring,T0,T1,T2]
      unfold doubleRatio
      have Q:((e+1:ℕ):ℚ)=d-1:=by unfold d;push_cast;ring
      rw [Q]

theorem exact {A:ℚ} (hA:1/2<A) (J e:ℕ) (H:2*e≤J):
    (∑r∈range (e+1),term A J e r)=
      poch (1/2) e*poch (parameter J e) e*doubleRatio A J e:=by
  rw [factorization hA J e H,ratio_exact hA J e H]

#print axioms exact
end
end AdS4CFT3.MellinOddKKDoubleShiftedRadialSum
