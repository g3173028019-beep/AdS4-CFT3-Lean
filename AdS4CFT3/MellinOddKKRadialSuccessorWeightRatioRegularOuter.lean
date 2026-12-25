import AdS4CFT3.MellinOddKKRadialSuccessorWeightRatioRegular
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Exact finite original regular-shell outer recurrence

The shifted physical angular parameters are unchanged. Combine
the depth-independent regular radial weight with a finite sum
decomposition. The new radial moment is the value at one of a
zero-constant polynomial primitive, not an assumed integral or
a claim of elementary closed collapse. This result is restricted
to original regular support; no clipped envelope theorem is used.
-/
namespace AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
open Finset
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
open MellinOddKKPrunedShellPhysicalTransfer (direct)
noncomputable section

def weighted (A:ℚ) (J d r L:ℕ):ℚ:=
    clipped A J d*radialFactor A J d r*scaleFactor A J r*
      readout (A+r) (J-2*r) (d-r) L

theorem weighted_regular_shift {A:ℚ} (HA:1/2<A) (J e r L:ℕ)
    (HJ:2*(r+1)≤J) (Hreg:2*(e+1)≤J):
    weighted A J (e+1) (r+1) L=
      (-successorK A J*((J:ℚ)-r-3/2)/(r+1))*
        weighted (A+1) (J-2) e r L:=by
  unfold weighted
  rw [regular_weight_shift HA J e r HJ Hreg,
    show A+((r+1:ℕ):ℚ)=A+1+(r:ℚ) by push_cast;ring,
    show J-2*(r+1)=J-2-2*r by omega,
    show e+1-(r+1)=e-r by omega]
  ac_rfl

theorem direct_as_sum (A:ℚ) (J d L:ℕ):
    direct A J d L=∑r∈range (min d ((J-L)/2)+1),weighted A J d r L:=by
  unfold direct
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  unfold weighted
  ac_rfl

/-- Exact value at 1 of the zero-constant primitive of the finite
radial weighted polynomial. No infinite sum or integration input. -/
def radialMoment (A:ℚ) (J d L:ℕ):ℚ:=
    ∑r∈range (min d ((J-L)/2)+1),weighted A J d r L/((r:ℚ)+1)

attribute [local irreducible] weighted successorK

theorem regular_direct_shift {A:ℚ} (HA:1/2<A) (J d k:ℕ)
    (HJ:2*(k+1)≤J) (Hreg:2*(d+1)≤J):
    let L:=J-2*(k+1)
    direct A J (d+1) L=
      weighted A J (d+1) 0 L+
      successorK A J*direct (A+1) (J-2) d L-
      successorK A J*((J:ℚ)-1/2)*radialMoment (A+1) (J-2) d L:=by
  let L:=J-2*(k+1)
  let m:=min d k
  let B:=weighted (A+1) (J-2) d
  change direct A J (d+1) L=
    weighted A J (d+1) 0 L+
      successorK A J*direct (A+1) (J-2) d L-
      successorK A J*((J:ℚ)-1/2)*radialMoment (A+1) (J-2) d L
  have L0:(J-L)/2=k+1:=by unfold L;omega
  have L1:(J-2-L)/2=k:=by unfold L;omega
  have M:min (d+1) (k+1)+1=m+2:=by
    unfold m
    by_cases D:d≤k
    · rw [min_eq_left D,min_eq_left (by omega:d+1≤k+1)]
    · rw [min_eq_right (by omega:k≤d),min_eq_right (by omega:k+1≤d+1)]
  rw [direct_as_sum A J (d+1) L,direct_as_sum (A+1) (J-2) d L]
  unfold radialMoment
  rw [L0,L1,M,show min d k=m by rfl,
    sum_range_succ' (fun r=>weighted A J (d+1) r L) (m+1)]
  change (∑r∈range (m+1),weighted A J (d+1) (r+1) L)+weighted A J (d+1) 0 L=
    weighted A J (d+1) 0 L+
      successorK A J*(∑r∈range (m+1),B r L)-
      successorK A J*((J:ℚ)-1/2)*(∑r∈range (m+1),B r L/((r:ℚ)+1))
  have E:(∑r∈range (m+1),weighted A J (d+1) (r+1) L)=
      ∑r∈range (m+1),(-successorK A J*((J:ℚ)-r-3/2)/(r+1))*B r L:=by
    apply sum_congr rfl
    intro r hr
    have R:r≤m:=by have:=mem_range.mp hr;omega
    have Mle:m≤k:=min_le_right d k
    exact weighted_regular_shift HA J d r L (by omega) Hreg
  rw [E]
  have T:(∑r∈range (m+1),(-successorK A J*((J:ℚ)-r-3/2)/(r+1))*B r L)=
      successorK A J*(∑r∈range (m+1),B r L)-
        successorK A J*((J:ℚ)-1/2)*(∑r∈range (m+1),B r L/((r:ℚ)+1)):=by
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro r hr
    have P:((r:ℚ)+1)≠0:=by positivity
    field_simp [P] <;> ring
  rw [T]
  abel

-- Direct kernel compile, no separate transitive axiom traversal.
end
end AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
