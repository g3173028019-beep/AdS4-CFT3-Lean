import AdS4CFT3.MellinOddKKShiftedBetaCenteredFormula
import AdS4CFT3.MellinOddKKWeightedBetaOddShift
/-!
# Closed actual beta differences for tilt one and two

For the second and third Taylor observations, the original
second beta tilt is at most two. The parity selector and
linear/quadratic insertion formulas remove every inner sum
and yield these short products at arbitrary difference degree.
This provides an all-depth formula for the physical angular
readout two spin units above the original lowest band edge.
-/
namespace AdS4CFT3.MellinOddKKShiftedBetaLowTilt
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKBetaShiftedDifference (shifted)
open MellinOddKKWeightedCenteredDifference (centeredWeighted vanishes_if_odd)
open MellinOddKKWeightedBetaEvenShift (even_zero even_two)
open MellinOddKKWeightedBetaOddShift (odd_one)
open MellinOddKKShiftedBetaCenteredFormula (reduced)
noncomputable section

theorem B1 {v:ℚ} (hv:0<v):B v v 1 0=1/2:=by
  norm_num [B,poch]
  field_simp (disch:=positivity)
  <;> ring

theorem B2 {v:ℚ} (hv:0<v):B v v 2 0=(v+1)/(2*(2*v+1)):=by
  norm_num [B,poch]
  field_simp (disch:=positivity)
  <;> ring

theorem tilt1 {u v:ℚ} (hu:0<u) (hv:0<v) (n:ℕ):
    shifted u (v+1) v n=centeredWeighted u v n 0-centeredWeighted u v n 1:=by
  have T:=MellinOddKKShiftedBetaCenteredFormula.actual hu hv n 1
  norm_num only [Nat.cast_one] at T
  rw [T]
  unfold reduced
  rw [B1 hv]
  norm_num [sum_range_succ,Nat.choose_succ_succ]
  <;> ring

theorem tilt2 {u v:ℚ} (hu:0<u) (hv:0<v) (n:ℕ):
    shifted u (v+2) v n=(2*v+1)/(2*(v+1))*
      (centeredWeighted u v n 0-2*centeredWeighted u v n 1+
        centeredWeighted u v n 2):=by
  have T:=MellinOddKKShiftedBetaCenteredFormula.actual hu hv n 2
  norm_num only [Nat.cast_ofNat] at T
  rw [T]
  unfold reduced
  rw [B2 hv]
  norm_num [sum_range_succ,Nat.choose_succ_succ]
  field_simp (disch:=positivity) <;> ring

def e0 (u v:ℚ) (d:ℕ):ℚ:=(1/4:ℚ)^d*poch (1/2) d*MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+1/2) d
def e2 (u v:ℚ) (d:ℕ):ℚ:=(1/4:ℚ)^d*poch (1/2) d*
  (MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+1/2) d-v/(v+1/2)*MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+3/2) d)
def o1 (u v:ℚ) (d:ℕ):ℚ:=
  (1/2:ℚ)^(2*d+1)*(((2*d+1:ℕ):ℚ)/2)*poch (1/2) d/
    (v+1/2)*MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+3/2) d

theorem one_even {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    shifted u (v+1) v (2*d)=e0 u v d:=by
  rw [tilt1 hu hv,vanishes_if_odd u v (2*d) 1 (by omega),sub_zero,even_zero hu hv];rfl

theorem one_odd {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    shifted u (v+1) v (2*d+1)=o1 u v d:=by
  rw [tilt1 hu hv,vanishes_if_odd u v (2*d+1) 0 (by omega),zero_sub,odd_one hu hv]
  unfold o1;ring

theorem two_even {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    shifted u (v+2) v (2*d)=(2*v+1)/(2*(v+1))*(e0 u v d+e2 u v d):=by
  rw [tilt2 hu hv,vanishes_if_odd u v (2*d) 1 (by omega),mul_zero,sub_zero,
    even_zero hu hv,even_two hu hv];rfl

theorem two_odd {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    shifted u (v+2) v (2*d+1)=(2*v+1)/(v+1)*o1 u v d:=by
  have E:centeredWeighted u v (2*d+1) 1= -o1 u v d:=by
    rw [odd_one hu hv];unfold o1;ring
  rw [tilt2 hu hv,vanishes_if_odd u v (2*d+1) 0 (by omega),
    vanishes_if_odd u v (2*d+1) 2 (by omega),E]
  field_simp (disch:=positivity) <;> ring

#print axioms one_even
#print axioms one_odd
#print axioms two_even
#print axioms two_odd
end
end AdS4CFT3.MellinOddKKShiftedBetaLowTilt
