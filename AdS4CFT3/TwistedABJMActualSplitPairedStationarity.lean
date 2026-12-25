import AdS4CFT3.TwistedABJMActualSplitPairedWallRows
/-! # Actual split angular wall exclusion and phase stationarity

The angular transfer direction removes phase from one color and adds it
to another, preserving the forced mean. If both coordinates can move
inward, maximization implies the physical real row at the donor is not
larger than at the recipient. The strict wall row comparison therefore
excludes either cutoff. All exact angular rows are then equal. Radial
variations in the mean-zero subspace force the phase gradients to vanish,
since their exact total is zero by radial reciprocity and balanced labels.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set Filter
variable {N k:ℕ}{A B d:ℝ}

def actualSplitTransfer(i j:Fin N):ActualPairedRealPoint N:=
  fun u=>(if u=j then 1 else 0)-(if u=i then 1 else 0)

theorem actual_split_transfer_sum(i j:Fin N):
    ∑u:Fin N,actualSplitTransfer i j u=0:=by
  simp [actualSplitTransfer,Finset.sum_sub_distrib]

theorem actual_split_transfer_pairing(g:ActualPairedRealPoint N)(i j:Fin N):
    ∑u:Fin N,g u*actualSplitTransfer i j u=g j-g i:=by
  unfold actualSplitTransfer
  simp_rw [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem actual_split_line_mean(x v:ActualPairedRealPoint N)(m:ℝ)(X:∑i:Fin N,x i=m)
    (V:∑i:Fin N,v i=0)(t:ℝ):
    ∑i:Fin N,actualPairedLine x v t i=m:=by
  simp [actualPairedLine,Finset.sum_add_distrib,←Finset.mul_sum,X,V]

theorem actual_split_saddle_angle_transfer_order(S:ActualSplitControlledSaddle N k A B d)
    (P:actualSplitNaturalParameters A B)(i j:Fin N)
    (I:S.lowerCut<S.δ i)(J:S.δ j<S.upperCut):
    actualSplitPairedRealRow k A B S.x S.δ i≤actualSplitPairedRealRow k A B S.x S.δ j:=by
  by_cases E:i=j
  · subst j;exact le_rfl
  let v:=actualSplitTransfer i j
  let ε:=min (S.δ i-S.lowerCut) (S.upperCut-S.δ j)
  have ε0:0<ε:=lt_min (sub_pos.mpr I) (sub_pos.mpr J)
  let f(t:ℝ):ℝ:=actualSplitPairedEnergy k A B d S.x (actualPairedLine S.δ v t)
  have V(t:ℝ)(T:t∈Icc 0 ε):actualPairedLine S.δ v t∈actualSplitAngleBox N d S.lowerCut S.upperCut:=by
    apply (actual_split_angle_box_mem _ _ _ _).mpr
    refine ⟨fun u=>?_,actual_split_line_mean _ _ _ ((actual_split_angle_box_mem _ _ _ _).mp S.δ_mem).2
      (actual_split_transfer_sum i j) t⟩
    have X:=actual_split_saddle_angle_bounds S u
    have B1:t≤S.δ i-S.lowerCut:=T.2.trans (min_le_left _ _)
    have B2:t≤S.upperCut-S.δ j:=T.2.trans (min_le_right _ _)
    by_cases U:u=i
    · subst u
      simp only [actualPairedLine,v,actualSplitTransfer,E,if_false,if_true,zero_sub,mul_neg,mul_one]
      exact ⟨by linarith,by linarith [T.1,X.2]⟩
    · by_cases U':u=j
      · subst u
        simp only [actualPairedLine,v,actualSplitTransfer,U,if_false,if_true,sub_zero,mul_one]
        exact ⟨by linarith [T.1,X.1],by linarith⟩
      · simpa [actualPairedLine,v,actualSplitTransfer,U,U'] using X
  have M:IsMaxOn f (Icc 0 ε) 0:=by
    intro t T
    unfold f
    rw [actual_paired_line_zero]
    exact S.saddle S.x S.x_mem (actualPairedLine S.δ v t) (V t T)
  let g:=actualSplitPairedAngleGradient k A B S.x S.δ
  have Der:HasDerivAt f (∑u:Fin N,g u*v u) 0:=
    actual_split_paired_energy_angle_direction_deriv k A B d P S.x S.δ v (actual_split_saddle_allowed S)
  have Cone:ε∈posTangentConeAt (Icc (0:ℝ) ε) 0:=by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add,segment_eq_Icc ε0.le]
  have Contr:=M.isLocalMaxOn.hasFDerivWithinAt_nonpos Der.hasFDerivAt.hasFDerivWithinAt Cone
  have Z:(∑u:Fin N,g u*v u)*ε≤0:=by simpa [mul_comm] using Contr
  have G:∑u:Fin N,g u*v u=g j-g i:=actual_split_transfer_pairing g i j
  rw [G] at Z
  have H:g j-g i≤0:=nonpos_of_mul_nonpos_left Z ε0
  unfold g actualSplitPairedAngleGradient at H
  have K:0<2*Real.pi:=by positivity
  have L:(-actualSplitPairedRealRow k A B S.x S.δ j)/(2*Real.pi)≤
      (-actualSplitPairedRealRow k A B S.x S.δ i)/(2*Real.pi):=by linarith
  have Q:=-(actualSplitPairedRealRow k A B S.x S.δ j)
  exact neg_le_neg_iff.mp ((div_le_div_iff_of_pos_right K).mp L)

theorem actual_split_center_below_exists(hN:0<N)(S:ActualSplitControlledSaddle N k A B d):
    ∃j:Fin N,S.δ j≤ -d:=by
  by_contra! H
  have NE:(univ:Finset (Fin N)).Nonempty:=⟨⟨0,hN⟩,mem_univ _⟩
  have V:=Finset.sum_lt_sum_of_nonempty NE (f:=fun _:Fin N=> -d) (g:=S.δ) (fun j _=>H j)
  rw [((actual_split_angle_box_mem _ _ _ _).mp S.δ_mem).2] at V
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at V
  linarith

theorem actual_split_center_above_exists(hN:0<N)(S:ActualSplitControlledSaddle N k A B d):
    ∃j:Fin N,-d≤S.δ j:=by
  by_contra! H
  have NE:(univ:Finset (Fin N)).Nonempty:=⟨⟨0,hN⟩,mem_univ _⟩
  have V:=Finset.sum_lt_sum_of_nonempty NE (f:=S.δ) (g:=fun _:Fin N=> -d) (fun j _=>H j)
  rw [((actual_split_angle_box_mem _ _ _ _).mp S.δ_mem).2] at V
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at V
  linarith

theorem actual_split_saddle_angle_interior(hN:0<N)(S:ActualSplitControlledSaddle N k A B d)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B):
    ∀i:Fin N,S.lowerCut<S.δ i∧S.δ i<S.upperCut:=by
  intro i
  have I:=actual_split_saddle_angle_bounds S i
  constructor
  · by_contra! E
    have W:S.δ i=S.lowerCut:=le_antisymm E I.1
    obtain ⟨j,J⟩:=actual_split_center_above_exists hN S
    have T:=actual_split_saddle_angle_transfer_order S P j i (S.lower_mean.trans_le J)
      (by rw [W];linarith [S.lower_mean,S.upper_mean])
    have F:=actual_split_saddle_row_above_center S P D j J
    have G:=actual_split_saddle_lower_wall_row S P D i W
    linarith
  · by_contra! E
    have W:S.δ i=S.upperCut:=le_antisymm I.2 E
    obtain ⟨j,J⟩:=actual_split_center_below_exists hN S
    have T:=actual_split_saddle_angle_transfer_order S P i j
      (by rw [W];linarith [S.lower_mean,S.upper_mean]) (J.trans_lt S.upper_mean)
    have F:=actual_split_saddle_row_below_center S P D j J
    have G:=actual_split_saddle_upper_wall_row S P D i W
    linarith

theorem actual_split_saddle_real_rows_equal(hN:0<N)(S:ActualSplitControlledSaddle N k A B d)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)(i j:Fin N):
    actualSplitPairedRealRow k A B S.x S.δ i=actualSplitPairedRealRow k A B S.x S.δ j:=by
  have H:=actual_split_saddle_angle_interior hN S P D
  exact le_antisymm (actual_split_saddle_angle_transfer_order S P i j (H i).1 (H j).2)
    (actual_split_saddle_angle_transfer_order S P j i (H j).1 (H i).2)

theorem actual_split_phase_gradient_sum(A B d:ℝ)(P:actualSplitNaturalParameters A B)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B)
    (Mean:∑i:Fin N,δ i= -(N:ℝ)*d):
    ∑i:Fin N,actualSplitPairedPhaseGradient k A B d x δ i=0:=by
  let W:=actualSplitPairedW A B x δ
  have E:(∑i:Fin N,∑j:Fin N,W i j)=(N:ℝ)^2-(∑i:Fin N,∑j:Fin N,W i j):=by
    calc
      _=∑i:Fin N,∑j:Fin N,W j i:=Finset.sum_comm
      _=∑i:Fin N,∑j:Fin N,(1-W i j):=sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>actual_split_paired_W_reciprocal A B P x δ OK i j))
      _=_:=by simp [Finset.sum_sub_distrib,pow_two]
  let l(i:Fin N):ℝ:=(N:ℝ)-2*(i.val:ℝ)-1
  have Odd(i:Fin N):l i.rev= -l i:=by unfold l;rw [actual_paired_rev_val_real];ring
  have L:∑i:Fin N,l i=0:=by
    have V:(∑i:Fin N,l i.rev)=∑i:Fin N,l i:=Equiv.sum_comp Fin.revPerm l
    simp_rw [Odd,Finset.sum_neg_distrib] at V
    linarith
  have SumPhase:(∑i:Fin N,(d+δ i))=0:=by rw [Finset.sum_add_distrib,Mean];simp
  have F:(∑i:Fin N,actualPairedSplitLinear k d δ i)=0:=by
    unfold actualPairedSplitLinear
    change (∑i:Fin N,(l i-(k:ℝ)*(d+δ i)/(2*Real.pi)))=0
    simp_rw [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,L,SumPhase]
    simp
  unfold actualSplitPairedPhaseGradient
  change (∑i:Fin N,((N:ℝ)-2*(∑j:Fin N,W i j)+actualPairedSplitLinear k d δ i))=0
  simp_rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,F]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,add_zero]
  nlinarith [E]

theorem actual_split_saddle_phase_stationarity(S:ActualSplitControlledSaddle N k A B d)
    (P:actualSplitNaturalParameters A B)(i:Fin N):
    actualSplitPairedPhaseGradient k A B d S.x S.δ i=0:=by
  let g:=actualSplitPairedPhaseGradient k A B d S.x S.δ
  have G:∑i:Fin N,g i=0:=actual_split_phase_gradient_sum A B d P S.x S.δ (actual_split_saddle_allowed S)
    ((actual_split_angle_box_mem _ _ _ _).mp S.δ_mem).2
  let f(t:ℝ):ℝ:=actualSplitPairedEnergy k A B d (actualPairedLine S.x g t) S.δ
  have C:ContinuousAt (fun t:ℝ=>‖actualPairedLine S.x g t‖) 0:=(actual_paired_line_continuous S.x g).norm.continuousAt
  have E:‖actualPairedLine S.x g 0‖<S.radialBox:=by rw [actual_paired_line_zero];exact S.x_interior
  have Near:=C.eventually (eventually_lt_nhds E)
  have Min:IsLocalMin f 0:=by
    unfold IsLocalMin
    filter_upwards [Near] with t T
    have V:actualPairedLine S.x g t∈actualSplitRadialBox N S.radialBox:=
      (actual_split_radial_box_mem _ _).mpr ⟨T.le,actual_split_line_mean _ _ _ ((actual_split_radial_box_mem _ _).mp S.x_mem).2 G t⟩
    unfold f
    rw [actual_paired_line_zero]
    exact S.saddle _ V S.δ S.δ_mem
  have Z:=Min.hasDerivAt_eq_zero (actual_split_paired_energy_radial_direction_deriv k A B d P S.x S.δ g (actual_split_saddle_allowed S))
  change (∑j:Fin N,g j*g j)=0 at Z
  have H:g i*g i≤∑j:Fin N,g j*g j:=single_le_sum (fun j _=>mul_self_nonneg (g j)) (mem_univ i)
  change g i=0
  nlinarith [Z,H]

#print axioms actual_split_saddle_angle_interior
#print axioms actual_split_saddle_real_rows_equal
#print axioms actual_split_saddle_phase_stationarity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
