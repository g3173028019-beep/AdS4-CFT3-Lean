import AdS4CFT3.TwistedABJMActualSplitPhysicalMeshEnergy
import AdS4CFT3.TwistedABJMActualSplitGlobalSaddle
/-! # Actual split global-saddle energy and centered first moment

The physical split natural interval contains -d strictly. Its
positive distance m to the nearer true wall permits a centered
sign trial of amplitude m/4. Subtracting the average sign
preserves the exact constrained angular mean. Since the radial
list has exactly zero mean, the constant correction contributes
no level energy. The angular comparison therefore imposes a
true first moment O(N^(3/2)) at fixed split parameters and level.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset
variable {N k:ℕ} {A B d:ℝ}

def actualSplitPhysicalMargin(A B d:ℝ):ℝ:=min (A+d) (B-d)

theorem actual_split_physical_margin_pos(D:-d∈actualSplitAllowedAngles A B):
    0<actualSplitPhysicalMargin A B d:=lt_min (by linarith [D.2]) (by linarith [D.1])

theorem actual_split_physical_true_energy_cap(hN:0<N)(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(S:ActualSplitControlledSaddle N k A B d):
    actualSplitPhysicalRenorm k A B d S.x S.δ≤actualSplitPhysicalCap k*(N:ℝ)*Real.sqrt (N:ℝ):=by
  have H:actualSplitPhysicalRenorm k A B d S.x S.δ≤
      actualSplitPhysicalRenorm k A B d (actualSplitPhysicalMesh N) S.δ:=by
    unfold actualSplitPhysicalRenorm
    exact add_le_add (actual_split_full_saddle_radial S P (actual_split_physical_mesh_mean_zero hN)) le_rfl
  exact H.trans (actual_split_physical_mesh_renorm_cap hN k P D S.δ (actual_split_saddle_allowed S))

theorem actual_split_physical_true_angle_cap(hN:0<N)(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(S:ActualSplitControlledSaddle N k A B d)
    (ε:ActualPairedRealPoint N)(OK:ε∈actualSplitFullAngleSet N A B d):
    actualSplitPhysicalRenorm k A B d S.x ε≤actualSplitPhysicalCap k*(N:ℝ)*Real.sqrt (N:ℝ):=by
  have H:actualSplitPhysicalRenorm k A B d S.x ε≤actualSplitPhysicalRenorm k A B d S.x S.δ:=by
    unfold actualSplitPhysicalRenorm
    exact add_le_add (actual_split_full_saddle_angle hN S P D OK) le_rfl
  exact H.trans (actual_split_physical_true_energy_cap hN P D S)

def actualSplitPhysicalSign(x:ActualPairedRealPoint N)(i:Fin N):ℝ:=if 0≤x i then 1 else -1
def actualSplitPhysicalSignMean(x:ActualPairedRealPoint N):ℝ:=
  (∑i:Fin N,actualSplitPhysicalSign x i)/(N:ℝ)
def actualSplitPhysicalSignTrial(A B d:ℝ)(x:ActualPairedRealPoint N):ActualPairedRealPoint N:=
  fun i=> -d-actualSplitPhysicalMargin A B d/4*(actualSplitPhysicalSign x i-actualSplitPhysicalSignMean x)

theorem actual_split_physical_sign_abs(x:ActualPairedRealPoint N)(i:Fin N):
    |actualSplitPhysicalSign x i|=1:=by unfold actualSplitPhysicalSign;split <;> norm_num

theorem actual_split_physical_sign_mean_abs(hN:0<N)(x:ActualPairedRealPoint N):
    |actualSplitPhysicalSignMean x|≤1:=by
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  unfold actualSplitPhysicalSignMean
  rw [abs_div,abs_of_pos n0,div_le_iff₀ n0,one_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [actual_split_physical_sign_abs,nsmul_eq_mul])

theorem actual_split_physical_sign_trial_allowed(hN:0<N)(D:-d∈actualSplitAllowedAngles A B)
    (x:ActualPairedRealPoint N):actualSplitPhysicalSignTrial A B d x∈actualSplitFullAngleSet N A B d:=by
  let m:=actualSplitPhysicalMargin A B d
  have m0:0<m:=actual_split_physical_margin_pos D
  have mA:m≤A+d:=min_le_left _ _
  have mB:m≤B-d:=min_le_right _ _
  constructor
  · intro i
    have H:|actualSplitPhysicalSign x i-actualSplitPhysicalSignMean x|≤2:=by
      obtain ⟨l,u⟩:=abs_le.mp (actual_split_physical_sign_mean_abs hN x)
      have V:|actualSplitPhysicalSign x i|≤1:=(actual_split_physical_sign_abs x i).le
      obtain ⟨l1,u1⟩:=abs_le.mp V
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have J:|m/4*(actualSplitPhysicalSign x i-actualSplitPhysicalSignMean x)|≤m/2:=by
      rw [abs_mul,abs_of_nonneg (show 0≤m/4 by positivity)]
      have E:=mul_le_mul_of_nonneg_left H (show 0≤m/4 by positivity)
      linarith
    change -B< -d-m/4*(actualSplitPhysicalSign x i-actualSplitPhysicalSignMean x)∧
      -d-m/4*(actualSplitPhysicalSign x i-actualSplitPhysicalSignMean x)<A
    exact ⟨by linarith [(abs_le.mp J).2],by linarith [(abs_le.mp J).1]⟩
  · have n0:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
    change (∑i:Fin N,actualSplitPhysicalSignTrial A B d x i)= -(N:ℝ)*d
    have Q:(∑i:Fin N,actualSplitPhysicalSign x i)-(N:ℝ)*actualSplitPhysicalSignMean x=0:=by
      unfold actualSplitPhysicalSignMean
      field_simp [n0] <;> ring
    simp only [actualSplitPhysicalSignTrial,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Q,mul_zero,sub_zero]
    ring

theorem actual_split_physical_sign_pair(x:ActualPairedRealPoint N)(i:Fin N):
    actualSplitPhysicalSign x i*x i=|x i|:=by
  unfold actualSplitPhysicalSign
  split
  · rename_i H;rw [one_mul,abs_of_nonneg H]
  · rename_i H;rw [neg_one_mul,abs_of_neg (lt_of_not_ge H)]

theorem actual_split_physical_sign_coupling(k:ℕ)(x:ActualPairedRealPoint N)
    (X:x∈actualSplitMeanSet N 0):
    -(k:ℝ)/(2*Real.pi)*(∑i:Fin N,(d+actualSplitPhysicalSignTrial A B d x i)*x i)=
      (k:ℝ)*actualSplitPhysicalMargin A B d/(8*Real.pi)*(∑i:Fin N,|x i|):=by
  have Q(i:Fin N):(d+actualSplitPhysicalSignTrial A B d x i)*x i=
      -(actualSplitPhysicalMargin A B d/4)*|x i|+
      (actualSplitPhysicalMargin A B d/4*actualSplitPhysicalSignMean x)*x i:=by
    rw [←actual_split_physical_sign_pair x i]
    unfold actualSplitPhysicalSignTrial
    ring
  change (∑i:Fin N,x i)=0 at X
  simp only [Q,Finset.sum_add_distrib,←Finset.mul_sum,X,mul_zero,add_zero]
  ring

theorem actual_split_physical_centered_first_moment(hN:0<N)(hk:0<k)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)
    (S:ActualSplitControlledSaddle N k A B d):
    (∑i:Fin N,|S.x i|)≤
      (8*Real.pi*actualSplitPhysicalCap k/((k:ℝ)*actualSplitPhysicalMargin A B d))*(N:ℝ)*Real.sqrt (N:ℝ):=by
  let ε:=actualSplitPhysicalSignTrial A B d S.x
  have OK:=actual_split_physical_sign_trial_allowed hN D S.x
  have H:=actual_split_physical_true_angle_cap hN P D S ε OK
  rw [actual_split_physical_renorm_exact k P S.x ε OK.1,sub_eq_add_neg,←neg_mul,←neg_div] at H
  dsimp only [ε] at H
  rw [actual_split_physical_sign_coupling k S.x S.x_mem.2] at H
  have J:(k:ℝ)*actualSplitPhysicalMargin A B d/(8*Real.pi)*(∑i:Fin N,|S.x i|)≤
      actualSplitPhysicalCap k*(N:ℝ)*Real.sqrt (N:ℝ):=by
    linarith [actual_equal_step_defect_nonneg S.x,actual_split_physical_pair_nonneg P S.x ε OK.1]
  have k0:0<(k:ℝ):=by exact_mod_cast hk
  have m0:=actual_split_physical_margin_pos D
  have p0:0<(k:ℝ)*actualSplitPhysicalMargin A B d/(8*Real.pi):=by positivity
  rw [show (8*Real.pi*actualSplitPhysicalCap k/((k:ℝ)*actualSplitPhysicalMargin A B d))*(N:ℝ)*Real.sqrt (N:ℝ)=
      (actualSplitPhysicalCap k*(N:ℝ)*Real.sqrt (N:ℝ))/((k:ℝ)*actualSplitPhysicalMargin A B d/(8*Real.pi)) by
        field_simp [k0.ne',m0.ne',Real.pi_ne_zero] <;> ring,le_div_iff₀ p0]
  simpa only [mul_comm] using J

#print axioms actual_split_physical_true_energy_cap
#print axioms actual_split_physical_centered_first_moment
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
