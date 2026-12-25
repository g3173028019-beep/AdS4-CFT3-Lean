import AdS4CFT3.D4FluxActualBosonTensorCentralRanks
import AdS4CFT3.D4FluxActualBosonLensLevelCount

/-! # Genuine full/zero bosonic common-level selection at k=1 and k=2

For each of the nine true physical angular branches, the
polynomial degree plus actual covariant form degree has
the same central residue as the common OSp level N
(the tensor branch uses the verified actual TT rank parity).
The k=1 or k=2 geometric deck projection therefore keeps
all actual propagating bosonic modes at N when k|N−m and
none otherwise. Combining the independently counted actual
round modes gives exactly 128 h_N in the permitted sector.
This is a consequence of actual harmonic/charge geometry,
not a projected SO(8) field table.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace AdS4CFT3.D4FluxActualBosonCentralLevelCount
open D4FluxActualBosonAngularRankJoin (scalar coOne coTwo coThree tensor)
open D4FluxActualBosonLevelCount
open D4FluxActualBosonLensAngularRankJoin
open D4FluxActualBosonLensLevelCount
open D4FluxActualBosonFormCentralRanks (scalar_central coexact_central signed_central)
open D4FluxActualBosonTensorCentralRanks (central_tensor center_shift)
open D4FluxActualClosedFormAllGradeDimension (harmonicPoly)

theorem graviton_central (N:ℕ) {k:ℕ} (hk:0<k) (hK:k≤2) (m:ℤ):
    lensGraviton N k m=if (k:ℤ)∣(N:ℤ)-m then graviton N else 0:=by
  unfold lensGraviton scalarRank graviton scalar
  rw [scalar_central N hk hK]
  split_ifs <;>simp
theorem vectorLight_central (N:ℕ) {k:ℕ} (hk:0<k) (hK:k≤2) (m:ℤ):
    lensVectorLight N k m=if (k:ℤ)∣(N:ℤ)-m then vectorLight N else 0:=by
  unfold lensVectorLight oneRank vectorLight coOne
  rw [coexact_central N 1 hk hK]
  have E:(N:ℤ)+1+1-m=(N:ℤ)-m+2*1:=by ring
  norm_num only [Nat.cast_one]
  simp only [E,center_shift hk hK]
  split_ifs <;>simp
theorem vectorC3_central (N:ℕ) {k:ℕ} (hk:0<k) (hK:k≤2) (m:ℤ):
    lensVectorC3 N k m=if (k:ℤ)∣(N:ℤ)-m then vectorC3 N else 0:=by
  unfold lensVectorC3 vectorC3
  by_cases H:1≤N
  · rw [if_pos H,if_pos H]
    unfold twoRank coTwo
    rw [coexact_central (N-1) 2 hk hK]
    have E:((N-1:ℕ):ℤ)+2+1-m=(N:ℤ)-m+2*1:=by rw [Nat.cast_sub H,Nat.cast_one];ring
    norm_num only [Nat.cast_ofNat]
    simp only [E,center_shift hk hK]
    split_ifs <;>simp
  · simp [H]
theorem vectorHeavy_central (N:ℕ) {k:ℕ} (hk:0<k) (hK:k≤2) (m:ℤ):
    lensVectorHeavy N k m=if (k:ℤ)∣(N:ℤ)-m then vectorHeavy N else 0:=by
  unfold lensVectorHeavy vectorHeavy
  by_cases H:2≤N
  · rw [if_pos H,if_pos H]
    unfold oneRank coOne
    rw [coexact_central (N-2) 1 hk hK]
    have E:((N-2:ℕ):ℤ)+1+1-m=(N:ℤ)-m:=by rw [Nat.cast_sub H,Nat.cast_ofNat];ring
    norm_num only [Nat.cast_one]
    rw [E]
    split_ifs <;>simp
  · simp [H]
theorem scalarLight_central (N:ℕ) {k:ℕ} (hk:0<k) (hK:k≤2) (m:ℤ):
    lensScalarLight N k m=if (k:ℤ)∣(N:ℤ)-m then scalarLight N else 0:=by
  unfold lensScalarLight scalarLight scalarRank scalar
  rw [scalar_central (N+2) hk hK]
  have E:((N+2:ℕ):ℤ)-m=(N:ℤ)-m+2*1:=by push_cast;ring
  simp only [E,center_shift hk hK]
  split_ifs <;>simp
theorem pseudoLight_central (N:ℕ) {k:ℕ} (hk:0<k) (hK:k≤2) (m:ℤ):
    lensPseudoLight N k m=if (k:ℤ)∣(N:ℤ)-m then pseudoLight N else 0:=by
  unfold lensPseudoLight pseudoLight threeRank coThree
  rw [signed_central N false hk hK]
  have E:(N:ℤ)+4-m=(N:ℤ)-m+2*2:=by ring
  simp only [E,center_shift hk hK]
  split_ifs <;>simp
theorem tensor_central (N:ℕ) {k:ℕ} (hk:0<k) (hK:k≤2) (m:ℤ):
    lensTensorScalar N k m=if (k:ℤ)∣(N:ℤ)-m then scalarTT N else 0:=by
  unfold lensTensorScalar scalarTT tensorRank tensor
  rw [central_tensor N hk hK]
  split_ifs <;>simp
theorem pseudoHeavy_central (N:ℕ) {k:ℕ} (hk:0<k) (hK:k≤2) (m:ℤ):
    lensPseudoHeavy N k m=if (k:ℤ)∣(N:ℤ)-m then pseudoHeavy N else 0:=by
  unfold lensPseudoHeavy pseudoHeavy
  by_cases H:2≤N
  · rw [if_pos H,if_pos H]
    unfold threeRank coThree
    rw [signed_central (N-2) true hk hK]
    have E:((N-2:ℕ):ℤ)+4-m=(N:ℤ)-m+2*1:=by rw [Nat.cast_sub H,Nat.cast_ofNat];ring
    simp only [E,center_shift hk hK]
    split_ifs <;>simp
  · simp [H]
theorem scalarHeavy_central (N:ℕ) {k:ℕ} (hk:0<k) (hK:k≤2) (m:ℤ):
    lensScalarHeavy N k m=if (k:ℤ)∣(N:ℤ)-m then scalarHeavy N else 0:=by
  unfold lensScalarHeavy scalarHeavy
  by_cases H:2≤N
  · rw [if_pos H,if_pos H]
    unfold scalarRank scalar
    rw [scalar_central (N-2) hk hK]
    have E:((N-2:ℕ):ℤ)-m=(N:ℤ)-m+2*(-1):=by rw [Nat.cast_sub H,Nat.cast_ofNat];ring
    simp only [E,center_shift hk hK]
    split_ifs <;>simp
  · simp [H]

theorem complete_central_count (N:ℕ) {k:ℕ} (hk:0<k) (hK:k≤2) (m:ℤ):
    actualLensBoson N k m=
      if (k:ℤ)∣(N:ℤ)-m then 128*harmonicPoly N else 0:=by
  unfold actualLensBoson
  rw [graviton_central N hk hK,vectorLight_central N hk hK,vectorC3_central N hk hK,
    vectorHeavy_central N hk hK,scalarLight_central N hk hK,pseudoLight_central N hk hK,
    tensor_central N hk hK,pseudoHeavy_central N hk hK,scalarHeavy_central N hk hK]
  split_ifs
  · exact complete_actual_boson_count N
  · norm_num
theorem round_deck_count (N:ℕ) (m:ℤ):
    actualLensBoson N 1 m=128*harmonicPoly N:=by
  rw [complete_central_count N (by decide:0<1) (by decide:1≤2) m]
  simp
theorem double_cover_count (N:ℕ):
    actualLensBoson N 2 0=if (2:ℤ)∣(N:ℤ) then 128*harmonicPoly N else 0:=by
  rw [complete_central_count N (by decide:0<2) (by decide:2≤2) 0]
  simp
end D4FluxActualBosonCentralLevelCount
#print axioms AdS4CFT3.D4FluxActualBosonCentralLevelCount.complete_central_count
