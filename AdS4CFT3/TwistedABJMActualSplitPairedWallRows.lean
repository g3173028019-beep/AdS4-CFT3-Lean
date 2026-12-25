import AdS4CFT3.TwistedABJMActualSplitPairedSion
import AdS4CFT3.TwistedABJMActualSplitPairedDerivative
/-! # True real row inequalities at both split angular walls
At an upper endpoint the self logarithm outruns the radial CS term
and every other row entry from below. A color at or below the prescribed
mean has every entry uniformly bounded above, and vice versa at the
lower endpoint. Comparing two colors, not relying on nonexistent angular
oddness, gives a strict original physical row inequality required for the
mean-preserving angular variation.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set
variable {N k:ℕ}{A B d:ℝ}

theorem actual_split_saddle_allowed(S:ActualSplitControlledSaddle N k A B d):
    S.δ∈actualSplitPairedAllowed N A B:=
  actual_split_angle_box_allowed A B d S.lowerCut S.upperCut S.lower_interior S.upper_interior S.δ_mem

theorem actual_split_saddle_x_bound(S:ActualSplitControlledSaddle N k A B d)(i:Fin N):
    |S.x i|≤S.radialBox:=by
  rw [←Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans S.x_interior.le

theorem actual_split_saddle_angle_bounds(S:ActualSplitControlledSaddle N k A B d)(i:Fin N):
    S.lowerCut≤S.δ i∧S.δ i≤S.upperCut:=
  ((actual_split_angle_box_mem _ _ _ _).mp S.δ_mem).1 i

theorem actual_split_saddle_pair_radial_bound(S:ActualSplitControlledSaddle N k A B d)(i j:Fin N):
    |actualPairedRadialDiff S.x i j|≤2*S.radialBox:=by
  unfold actualPairedRadialDiff
  have E:=abs_sub_le (S.x j) 0 (S.x i)
  rw [sub_zero,zero_sub,abs_neg] at E
  linarith [actual_split_saddle_x_bound S i,actual_split_saddle_x_bound S j]

theorem actual_split_saddle_entry_lower(S:ActualSplitControlledSaddle N k A B d)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)(i j:Fin N)
    (H:(-B-d)/2≤actualPairedAngleAvg S.δ i j):
    -S.realBound≤actualSplitPairedR A B S.x S.δ i j:=by
  have L:(-B-d)/2∈actualSplitAllowedAngles A B:=⟨by linarith [D.1],by linarith [D.1,D.2]⟩
  have E:= (S.comparison _ (actual_split_saddle_pair_radial_bound S i j)).1
  exact E.trans ((actual_split_joint_real_matter_angle_strict A B P _).monotoneOn L
    (actual_split_paired_angle_allowed_avg A B _ (actual_split_saddle_allowed S) i j) H)

theorem actual_split_saddle_entry_upper(S:ActualSplitControlledSaddle N k A B d)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)(i j:Fin N)
    (H:actualPairedAngleAvg S.δ i j≤(A-d)/2):
    actualSplitPairedR A B S.x S.δ i j≤S.realBound:=by
  have U:(A-d)/2∈actualSplitAllowedAngles A B:=⟨by linarith [D.1,D.2],by linarith [D.2]⟩
  have E:= (S.comparison _ (actual_split_saddle_pair_radial_bound S i j)).2
  exact ((actual_split_joint_real_matter_angle_strict A B P _).monotoneOn
    (actual_split_paired_angle_allowed_avg A B _ (actual_split_saddle_allowed S) i j) U H).trans E

theorem actual_split_saddle_row_below_center(S:ActualSplitControlledSaddle N k A B d)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)(i:Fin N)
    (H:S.δ i≤ -d):
    actualSplitPairedRealRow k A B S.x S.δ i≤(k:ℝ)*S.radialBox+(N:ℝ)*S.realBound:=by
  have E(j:Fin N):actualSplitPairedR A B S.x S.δ i j≤S.realBound:=by
    apply actual_split_saddle_entry_upper S P D
    unfold actualPairedAngleAvg
    linarith [(actual_split_saddle_angle_bounds S j).2,S.upper_interior]
  have V:=Finset.sum_le_sum (s:=univ) (fun j (_:j∈(univ:Finset (Fin N)))=>E j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at V
  unfold actualSplitPairedRealRow
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp (actual_split_saddle_x_bound S i)).2 (show 0≤(k:ℝ) by positivity)]

theorem actual_split_saddle_row_above_center(S:ActualSplitControlledSaddle N k A B d)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)(i:Fin N)
    (H:-d≤S.δ i):
    -(k:ℝ)*S.radialBox-(N:ℝ)*S.realBound≤actualSplitPairedRealRow k A B S.x S.δ i:=by
  have E(j:Fin N):-S.realBound≤actualSplitPairedR A B S.x S.δ i j:=by
    apply actual_split_saddle_entry_lower S P D
    unfold actualPairedAngleAvg
    linarith [(actual_split_saddle_angle_bounds S j).1,S.lower_interior]
  have V:=Finset.sum_le_sum (s:=univ) (fun j (_:j∈(univ:Finset (Fin N)))=>E j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at V
  unfold actualSplitPairedRealRow
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp (actual_split_saddle_x_bound S i)).1 (show 0≤(k:ℝ) by positivity)]

theorem actual_split_sum_lower_self(r:Fin N→ℝ)(i:Fin N)(M:ℝ)(M0:0≤M)
    (H:∀j,j≠i→ -M≤r j):
    r i-(N:ℝ)*M≤∑j:Fin N,r j:=by
  have E(j:Fin N):(if j=i then r i+M else 0)-M≤r j:=by by_cases J:j=i <;> simp [J,H] <;> linarith
  have V:=Finset.sum_le_sum (s:=univ) (fun j (_:j∈(univ:Finset (Fin N)))=>E j)
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at V
  linarith

theorem actual_split_saddle_upper_wall_row(S:ActualSplitControlledSaddle N k A B d)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)(i:Fin N)
    (I:S.δ i=S.upperCut):
    (k:ℝ)*S.radialBox+(N:ℝ)*S.realBound<actualSplitPairedRealRow k A B S.x S.δ i:=by
  have E(j:Fin N):-S.realBound≤actualSplitPairedR A B S.x S.δ i j:=by
    apply actual_split_saddle_entry_lower S P D
    unfold actualPairedAngleAvg
    rw [I]
    linarith [(actual_split_saddle_angle_bounds S j).1,S.lower_interior,S.upper_mean]
  have V:=actual_split_sum_lower_self (actualSplitPairedR A B S.x S.δ i) i S.realBound S.bound_nonneg (fun j _=>E j)
  have Self:actualSplitPairedR A B S.x S.δ i i=actualSplitRealMatter A B 0 S.upperCut:=by
    unfold actualSplitPairedR actualPairedRadialDiff actualPairedAngleAvg
    rw [sub_self,I,show (S.upperCut+S.upperCut)/2=S.upperCut by ring]
  rw [Self] at V
  unfold actualSplitPairedRealRow
  linarith [S.upper_wall,mul_le_mul_of_nonneg_left (abs_le.mp (actual_split_saddle_x_bound S i)).1 (show 0≤(k:ℝ) by positivity)]

theorem actual_split_saddle_lower_wall_row(S:ActualSplitControlledSaddle N k A B d)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)(i:Fin N)
    (I:S.δ i=S.lowerCut):
    actualSplitPairedRealRow k A B S.x S.δ i< -(k:ℝ)*S.radialBox-(N:ℝ)*S.realBound:=by
  have E(j:Fin N):actualSplitPairedR A B S.x S.δ i j≤S.realBound:=by
    apply actual_split_saddle_entry_upper S P D
    unfold actualPairedAngleAvg
    rw [I]
    linarith [(actual_split_saddle_angle_bounds S j).2,S.upper_interior,S.lower_mean]
  have V:=actual_split_sum_lower_self (fun j=> -actualSplitPairedR A B S.x S.δ i j) i S.realBound S.bound_nonneg
    (fun j _=>neg_le_neg (E j))
  simp only [Finset.sum_neg_distrib] at V
  have Self:actualSplitPairedR A B S.x S.δ i i=actualSplitRealMatter A B 0 S.lowerCut:=by
    unfold actualSplitPairedR actualPairedRadialDiff actualPairedAngleAvg
    rw [sub_self,I,show (S.lowerCut+S.lowerCut)/2=S.lowerCut by ring]
  rw [Self] at V
  unfold actualSplitPairedRealRow
  linarith [S.lower_wall,mul_le_mul_of_nonneg_left (abs_le.mp (actual_split_saddle_x_bound S i)).2 (show 0≤(k:ℝ) by positivity)]

#print axioms actual_split_saddle_upper_wall_row
#print axioms actual_split_saddle_lower_wall_row
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
