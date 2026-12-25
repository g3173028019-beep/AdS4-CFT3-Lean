import AdS4CFT3.MellinOddKKFourTiltRelativeSmall
import AdS4CFT3.MellinOddKKLowestPlusFourShellReadout
import AdS4CFT3.MellinOddKKLowestWaveShellClosed
import AdS4CFT3.MellinOddKKNearLowestObservationCommon
/-!
# Short rational ratio of the third-lowest physical shell wave

Divide the actual lowest-plus-four shell by the independently
solved true lowest shell. All long beta and top-mark ladders
cancel analytically; the remaining five observations involve
at most five short products each, with shifts bounded by four.
The original absolute radial sum can subsequently be studied
through this relative rational factor.
-/
namespace AdS4CFT3.MellinOddKKLowestPlusFourRelativeShell
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKGeneralObservationDifference (mark)
open MellinOddKKLowTiltFivePhysicalMark (markRatio)
open MellinOddKKFourTiltRelativeSmall (relative)
open MellinOddKKNearLowestObservationCommon (base)
open MellinOddKKLowestWaveShellClosed (closed)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
open MellinOddKKFiniteEnvelopeInverse (inverse)
open MellinOddKKClosedCollinearInverse (scalar)
noncomputable section

def relMark (z:ℚ) (M D x h:ℕ):ℚ:=
    let a:=z+D+(M-2*D:ℕ)
    markRatio z M D h*(x.descFactorial h:ℚ)/poch (2*a+x) h*
      relative (z-1/2) a D h (x-h)

theorem mark_exact {z:ℚ} (hz:1/2<z) (M D x h:ℕ) (MD:2*D≤M) (D2:2≤D)
    (X:x≤4) (H:h≤x):mark z M D x h=base z M D*relMark z M D x h:=by
  unfold mark relMark base
  dsimp only
  let a:=z+D+(M-2*D:ℕ)
  have A:0<a:=by unfold a;positivity
  have E:a+(h:ℚ)+((x-h:ℕ):ℚ)=a+x:=by rw [Nat.cast_sub H];ring
  change coeff M D (2*D-h) z*(x.descFactorial h:ℚ)/poch (2*a+x) h*
    MellinOddKKBetaShiftedDifference.shifted (z-1/2) (a+x) (a+h) (2*D-h)=_
  rw [MellinOddKKLowTiltFivePhysicalMark.ratio_exact (by linarith:0<z) M D h MD D2 (by omega),
    ←E,MellinOddKKFourTiltRelativeSmall.exact (by linarith:0<z-1/2) A D h (x-h) D2 (by omega) (by omega)]
  ring

def obsRatio (z:ℚ) (M D x:ℕ):ℚ:=
    ∑u∈range (min x (2*D)+1),relMark z M D x (2*D-(2*D-x+u))

theorem observation_exact {z:ℚ} (hz:1/2<z) (m D x:ℕ) (HD:D≤m) (D2:2≤D) (X:x≤4):
    observed z (2*m) D x=base z (2*m) D*obsRatio z (2*m) D x:=by
  rw [MellinOddKKGeneralObservationDifference.exact hz m D x HD]
  unfold obsRatio
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  have U:u≤min x (2*D):=by have:=mem_range.mp hu;omega
  rw [mark_exact hz _ _ _ _ (by omega) D2 X (by omega)]

def shellRatio (z:ℚ) (M D:ℕ):ℚ:=
    let s:=M-2*D;let a:=z+D+s
    scalar (z+D) s 4*
      ∑x∈range 5,(-1:ℚ)^(4-x)*((4:ℕ).choose x:ℚ)*poch (2*a+x) 3*obsRatio z M D x

theorem exact {z:ℚ} (hz:1/2<z) (m D:ℕ) (H:D≤m) (D2:2≤D):
    readout z (2*m) D ((2*m-2*D)+4)=closed z (2*m) D*shellRatio z (2*m) D:=by
  let M:=2*m;let s:=M-2*D;let a:=z+D+s
  have B:base z M D=closed z M D:=by
    have L:=MellinOddKKLowestWaveShellClosed.actual hz m D H
    rw [MellinOddKKLowestWaveShellClosed.lowest_inverse,
      MellinOddKKNearLowestObservationCommon.zero hz m D H] at L
    exact L
  unfold readout inverse shellRatio
  dsimp only
  rw [ite_eq_right (by omega),show 2*m-2*D+4-(2*m-2*D)=4 by omega,ite_eq_right (by decide)]
  have E:(∑x∈range 5,(-1:ℚ)^(4-x)*((4:ℕ).choose x:ℚ)*poch (2*a+x) 3*
      observed z M D x)=base z M D*
      ∑x∈range 5,(-1:ℚ)^(4-x)*((4:ℕ).choose x:ℚ)*poch (2*a+x) 3*obsRatio z M D x:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    have X:x≤4:=by have:=mem_range.mp hx;omega
    rw [observation_exact hz m D x H D2 X]
    ring
  change scalar (z+D) s 4*(∑x∈range 5,(-1:ℚ)^(4-x)*((4:ℕ).choose x:ℚ)*
    poch (2*a+x) 3*observed z M D x)=_
  rw [E,B]
  ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKLowestPlusFourRelativeShell
