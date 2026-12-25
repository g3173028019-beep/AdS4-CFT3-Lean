import AdS4CFT3.DiskQESAngularUniformAxisExterior
import AdS4CFT3.DiskQESAngularSpectrum

/-!
# Frequency-uniform energy on the actual regular-axis strip

The exact normalizable branch Bₙ(t)=[(1−t)/(1+t)]^(n/2)
has the stronger weighted ratio estimate
(1−b²)Bₙ(t)² ≤ (1−t²)Bₙ(b)² for b≤t<1, n≥1.
Combining this with the common-support Green exterior and
|u(b)|≤C/(a n²) controls BOTH weighted first derivatives
at the physical axis, including the nonvanishing dipole.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk AnnularRT

theorem regular_ratio_monotone {b t : ℝ} (B0 : 0<b) (T : t∈Ico b 1):ratio t≤ratio b := by
  unfold ratio
  apply (div_le_div_iff₀ (by linarith only [B0,T.1]) (by linarith only [B0])).mpr
  nlinarith only [T.1]

theorem regular_ratio_gap_bound {b t : ℝ} (B0 : 0<b) (T : t∈Ico b 1):
    (1-b^2)*ratio t≤(1-t^2)*ratio b := by
  have L:(1+b)^2≤(1+t)^2:=by nlinarith only [T.1,mul_nonneg (sub_nonneg.mpr T.1) (show 0≤2+b+t by linarith only [B0,T.1])]
  have Rb:ratio b*(1+b)^2=1-b^2:=by unfold ratio;field_simp [show 1+b≠0 by linarith only [B0]];ring
  have Rt:ratio t*(1+t)^2=1-t^2:=by unfold ratio;field_simp [show 1+t≠0 by linarith only [B0,T.1]];ring
  rw [←Rb,←Rt]
  convert mul_le_mul_of_nonneg_left L (mul_nonneg (pos B0.le (T.1.trans_lt T.2)).le (pos (B0.trans_le T.1).le T.2).le) using 1 <;>ring

theorem regular_mode_weighted_ratio {n : ℕ} (N : 0<n) {b t : ℝ} (B0 : 0<b) (T : t∈Ico b 1):
    (1-b^2)*(B n t)^2≤(1-t^2)*(B n b)^2 := by
  have Bt:b<1:=T.1.trans_lt T.2
  have T0:0<t:=B0.trans_le T.1
  rw [square_factor n ⟨T0,T.2⟩,square_factor n ⟨B0,Bt⟩]
  obtain ⟨k,H⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt N)
  rw [H]
  simp only [pow_succ]
  have A:=regular_ratio_gap_bound B0 T
  have D:ratio t^k≤ratio b^k:=pow_le_pow_left₀ (pos T0.le T.2).le (regular_ratio_monotone B0 T) _
  have E:=mul_le_mul A D (pow_nonneg (pos T0.le T.2).le _) (mul_nonneg (Renyi.Disk.gap T0.le T.2).le (pos B0.le Bt).le)
  convert E using 1 <;>ring

theorem regular_branch_energy_exact (n c t : ℝ) (T : t∈Ioo (0:ℝ) 1):
    radialWeight t*(c*vel n t)^2+n^2*angularWeight t*(c*U n t)^2=
      (c*B n t)^2/(1-t^2)*(n^2*(n+t)^2+n^2*(1+n*t)^2/t^2) := by
  unfold radialWeight angularWeight ang vel U
  field_simp [T.1.ne',(Renyi.Disk.gap T.1.le T.2).ne'] <;> ring

theorem regular_branch_energy_bound {n : ℕ} (N : 0<n) {b t : ℝ} (B0 : 0<b) (T : t∈Ico b 1) (c : ℝ):
    radialWeight t*(c*vel n t)^2+(n:ℝ)^2*angularWeight t*(c*U n t)^2≤
      ((c*B n b)^2/(1-b^2))*(4*(n:ℝ)^4*(1+1/b^2)) := by
  have Bt:b<1:=T.1.trans_lt T.2
  have X:t∈Ioo (0:ℝ) 1:=⟨B0.trans_le T.1,T.2⟩
  have N1:1≤(n:ℝ):=by exact_mod_cast N
  have G:=Renyi.Disk.gap B0.le Bt
  have Gt:=Renyi.Disk.gap X.1.le X.2
  have A: (c*B n t)^2/(1-t^2)≤(c*B n b)^2/(1-b^2):=by
    apply (div_le_div_iff₀ Gt G).mpr
    convert mul_le_mul_of_nonneg_left (regular_mode_weighted_ratio N B0 T) (sq_nonneg c) using 1 <;>ring
  have H:(n:ℝ)+t≤2*(n:ℝ):=by linarith only [N1,T.2]
  have I:1+(n:ℝ)*t≤2*(n:ℝ):=by nlinarith only [N1,mul_le_mul_of_nonneg_left T.2.le (show 0≤(n:ℝ) by positivity)]
  have Hs:((n:ℝ)+t)^2≤(2*(n:ℝ))^2:=(sq_le_sq₀ (by linarith only [N1,X.1]) (by positivity)).mpr H
  have Is:(1+(n:ℝ)*t)^2≤(2*(n:ℝ))^2:=(sq_le_sq₀ (add_nonneg zero_le_one (mul_nonneg (by positivity) X.1.le)) (by positivity)).mpr I
  have B1:(n:ℝ)^2*((n:ℝ)+t)^2≤4*(n:ℝ)^4:=
    (mul_le_mul_of_nonneg_left Hs (sq_nonneg _)).trans_eq (by ring)
  have B2:(n:ℝ)^2*(1+(n:ℝ)*t)^2/t^2≤4*(n:ℝ)^4/b^2:=by
    apply (div_le_div_iff₀ (sq_pos_of_pos X.1) (sq_pos_of_pos B0)).mpr
    have U:=mul_le_mul_of_nonneg_left Is (sq_nonneg (n:ℝ))
    have D:b^2≤t^2:=(sq_le_sq₀ B0.le X.1.le).mpr T.1
    have E:=mul_le_mul_of_nonneg_right (U.trans_eq (by ring : (n:ℝ)^2*(2*(n:ℝ))^2=4*(n:ℝ)^4)) (sq_nonneg b)
    exact E.trans (mul_le_mul_of_nonneg_left D (by positivity))
  rw [regular_branch_energy_exact _ _ _ X]
  have W:=add_le_add B1 B2
  exact mul_le_mul A (W.trans_eq (by ring)) (by positivity) (by positivity)

theorem actual_positive_axis_uniform_energy {n : ℕ} (N : 0<n) {j : ℝ→ℝ} (J : InteriorSource j)
    {a b C : ℝ} (A : 0<a) (B0 : 0<b) (Bt : b<1) (C0 : 0≤C)
    (Bound : ∀x∈Icc (0:ℝ) 1,|j x|≤C) (Zr : ∀x∈Ioo (0:ℝ) a,j x=0)
    (Za : ∀x∈Icc b 1,j x=0) {t : ℝ} (T : t∈Ico b 1):
    modeWeakPair n (positiveLeadingResponse n j) (positiveLeadingResponse n j) t≤
      C^2*(4*(1+1/b^2)/(a^2*(1-b^2))) := by
  let u:=positiveLeadingResponse n j
  obtain ⟨c,E⟩:=actual_common_regular_axis_exterior N J B0 Za
  have Q:=actual_positive_mode_uniform_cubic_decay N J A C0 Bound Zr b ⟨B0.le,Bt.le⟩
  have R:|u b|≤C/(a*(n:ℝ)^2):=Q.trans ((mul_le_mul_of_nonneg_left
    (pow_le_one₀ B0.le Bt.le : b^3≤1) (by positivity : 0≤C/(a*(n:ℝ)^2))).trans_eq (mul_one _))
  have R2:(u b)^2≤(C/(a*(n:ℝ)^2))^2:=by
    have K:|u b|^2≤(C/(a*(n:ℝ)^2))^2:=(sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr R
    simpa only [sq_abs] using K
  have D:(c*B n b)^2≤(u b)^2:=by
    rw [show u b=c*U n b from (E b ⟨le_rfl,Bt⟩).1]
    unfold U
    have V:1≤(1+(n:ℝ)*b)^2:=by nlinarith only [mul_nonneg (show 0≤(n:ℝ) by positivity) B0.le,sq_nonneg ((n:ℝ)*b)]
    have W:=mul_le_mul_of_nonneg_left V (sq_nonneg (c*B n b))
    convert W using 1 <;>ring
  have P:=regular_branch_energy_bound N B0 T c
  have G:=Renyi.Disk.gap B0.le Bt
  have H:=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (D.trans R2) G.le)
    (show 0≤4*(n:ℝ)^4*(1+1/b^2) by positivity)
  have N0:0<(n:ℝ):=by exact_mod_cast N
  unfold modeWeakPair
  rw [show positiveLeadingResponse n j t=c*U n t from (E t T).1,(E t T).2]
  calc
    _=radialWeight t*(c*vel n t)^2+(n:ℝ)^2*angularWeight t*(c*U n t)^2:=by ring
    _≤_:=P.trans (H.trans_eq (by field_simp [A.ne',N0.ne',G.ne',B0.ne'] <;> ring))

#print axioms regular_mode_weighted_ratio
#print axioms actual_positive_axis_uniform_energy
end AdS4CFT3.DiskQES.Angular
