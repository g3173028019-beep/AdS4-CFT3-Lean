import AdS4CFT3.MellinOddKKShiftedBetaLowTilt
import AdS4CFT3.MellinOddKKLowTiltPhysicalMark
import AdS4CFT3.MellinOddKKWeightedBetaFourthInsertion
import AdS4CFT3.MellinOddKKWeightedBetaThirdInsertion
/-!
# Exact shifted-beta differences through tilt four, all degree

Parity and the exact cubic/quartic centered insertions close
the two remaining beta families needed for Taylor displacement
four. Their normalization is the actual centered beta moment
B(v,v,t,0), not an extrapolation from tilt one/two.
-/
namespace AdS4CFT3.MellinOddKKShiftedBetaFourTilt
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKBetaShiftedDifference (shifted)
open MellinOddKKWeightedCenteredDifference (centeredWeighted vanishes_if_odd)
open MellinOddKKShiftedBetaLowTilt (e0 e2 o1)
open MellinOddKKShiftedBetaCenteredFormula (reduced)
noncomputable section

def e4 (u v:ℚ) (d:ℕ):ℚ:=(1/4:ℚ)^d*poch (1/2) d*
  (MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+1/2) d-
    2*v/(v+1/2)*MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+3/2) d+
    v*(v+1)/((v+1/2)*(v+3/2))*MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+5/2) d)
def o3 (u v:ℚ) (d:ℕ):ℚ:=
  (1/2:ℚ)^(2*d+1)*(((2*d+1:ℕ):ℚ)/2)*poch (1/2) d/(v+1/2)*
    (MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+3/2) d-
      v/(v+3/2)*MellinOddKKWeightedBetaEvenShift.rec (u+1/2) (v+5/2) d)

theorem B3 {v:ℚ} (hv:0<v):B v v 3 0=(v+2)/(4*(2*v+1)):=by
  norm_num [B,poch]
  field_simp (disch:=positivity) <;> ring

theorem B4 {v:ℚ} (hv:0<v):B v v 4 0=(v+2)*(v+3)/(4*(2*v+1)*(2*v+3)):=by
  norm_num [B,poch]
  field_simp (disch:=positivity) <;> ring

theorem even3 {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    shifted u (v+3) v (2*d)=(2*v+1)/(2*(v+2))*(e0 u v d+3*e2 u v d):=by
  have H:=MellinOddKKShiftedBetaCenteredFormula.actual hu hv (2*d) 3
  norm_num only [Nat.cast_ofNat] at H
  rw [H]
  unfold reduced
  rw [B3 hv]
  norm_num [sum_range_succ,Nat.choose_succ_succ]
  rw [vanishes_if_odd u v (2*d) 1 (by omega),vanishes_if_odd u v (2*d) 3 (by omega),
    MellinOddKKWeightedBetaEvenShift.even_zero hu hv,MellinOddKKWeightedBetaEvenShift.even_two hu hv]
  unfold e0 e2
  field_simp (disch:=positivity) <;> ring

theorem odd3 {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    shifted u (v+3) v (2*d+1)=(2*v+1)/(2*(v+2))*(3*o1 u v d+o3 u v d):=by
  have H:=MellinOddKKShiftedBetaCenteredFormula.actual hu hv (2*d+1) 3
  norm_num only [Nat.cast_ofNat] at H
  rw [H]
  unfold reduced
  rw [B3 hv]
  norm_num [sum_range_succ,Nat.choose_succ_succ]
  rw [vanishes_if_odd u v (2*d+1) 0 (by omega),vanishes_if_odd u v (2*d+1) 2 (by omega),
    MellinOddKKWeightedBetaOddShift.odd_one hu hv,MellinOddKKWeightedBetaThirdInsertion.odd_three hu hv]
  unfold o1 o3
  field_simp (disch:=positivity) <;> ring

theorem even4 {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    shifted u (v+4) v (2*d)=(2*v+1)*(2*v+3)/(4*(v+2)*(v+3))*(e0 u v d+6*e2 u v d+e4 u v d):=by
  have H:=MellinOddKKShiftedBetaCenteredFormula.actual hu hv (2*d) 4
  norm_num only [Nat.cast_ofNat] at H
  rw [H]
  unfold reduced
  rw [B4 hv]
  norm_num [sum_range_succ,Nat.choose_succ_succ]
  rw [vanishes_if_odd u v (2*d) 1 (by omega),vanishes_if_odd u v (2*d) 3 (by omega),
    MellinOddKKWeightedBetaEvenShift.even_zero hu hv,MellinOddKKWeightedBetaEvenShift.even_two hu hv,
    MellinOddKKWeightedBetaFourthInsertion.even_four hu hv]
  unfold e0 e2 e4
  field_simp (disch:=positivity) <;> ring

theorem odd4 {u v:ℚ} (hu:0<u) (hv:0<v) (d:ℕ):
    shifted u (v+4) v (2*d+1)=(2*v+1)*(2*v+3)/((v+2)*(v+3))*(o1 u v d+o3 u v d):=by
  have H:=MellinOddKKShiftedBetaCenteredFormula.actual hu hv (2*d+1) 4
  norm_num only [Nat.cast_ofNat] at H
  rw [H]
  unfold reduced
  rw [B4 hv]
  norm_num [sum_range_succ,Nat.choose_succ_succ]
  rw [vanishes_if_odd u v (2*d+1) 0 (by omega),vanishes_if_odd u v (2*d+1) 2 (by omega),
    vanishes_if_odd u v (2*d+1) 4 (by omega),
    MellinOddKKWeightedBetaOddShift.odd_one hu hv,MellinOddKKWeightedBetaThirdInsertion.odd_three hu hv]
  unfold o1 o3
  field_simp (disch:=positivity) <;> ring

def small (u v:ℚ) (n t:ℕ):ℚ:=
  let d:=n/2
  if t≤2 then MellinOddKKLowTiltPhysicalMark.small u v n t else
  if t=3 then
    if n%2=0 then (2*v+1)/(2*(v+2))*(e0 u v d+3*e2 u v d)
      else (2*v+1)/(2*(v+2))*(3*o1 u v d+o3 u v d)
  else
    if n%2=0 then (2*v+1)*(2*v+3)/(4*(v+2)*(v+3))*(e0 u v d+6*e2 u v d+e4 u v d)
      else (2*v+1)*(2*v+3)/((v+2)*(v+3))*(o1 u v d+o3 u v d)

theorem exact {u v:ℚ} (hu:0<u) (hv:0<v) (n t:ℕ) (T:t≤4):
    shifted u (v+t) v n=small u v n t:=by
  by_cases L:t≤2
  · unfold small
    rw [ite_eq_left L]
    exact MellinOddKKLowTiltPhysicalMark.exact hu hv n t L
  · have E:t=3∨t=4:=by omega
    rcases E with rfl|rfl
    · unfold small
      norm_num only [Nat.cast_ofNat,show ¬(3:ℕ)≤2 by decide,ite_false,ite_true]
      split_ifs with H
      · conv_lhs=>rw [show n=2*(n/2) by omega]
        exact even3 hu hv _
      · conv_lhs=>rw [show n=2*(n/2)+1 by omega]
        exact odd3 hu hv _
    · unfold small
      norm_num only [Nat.cast_ofNat,show ¬(4:ℕ)≤2 by decide,show (4:ℕ)≠3 by decide,ite_false]
      split_ifs with H
      · conv_lhs=>rw [show n=2*(n/2) by omega]
        exact even4 hu hv _
      · conv_lhs=>rw [show n=2*(n/2)+1 by omega]
        exact odd4 hu hv _

#print axioms exact
end
end AdS4CFT3.MellinOddKKShiftedBetaFourTilt
