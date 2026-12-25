import AdS4CFT3.TwistedABJMActualSplitWallSlopeSelfBound
import AdS4CFT3.TwistedABJMActualPairedJacobianSchur
import AdS4CFT3.TwistedABJMActualSharpPreconditionedDeterminant
/-!
# True paired physical log determinant upper budget

The individual original row bound and determinant row-product
inequality retain separate wall distances: log|det J| is bounded
above by 2N log(k+2NC)+4 times the sum of actual self force magnitudes.
This controls the physical N^(3/2) scale but is not a claim that
the wall correction is negligible.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Matrix Complex Finset
variable {N k:ℕ} {A B d:ℝ}

lemma actual_edge_lower_row_abs_sum(k:ℕ)(g:Fin N→Fin N→ℂ)(i:Fin N):
    (∑v:PairNode N,‖edgeJacobian (k:ℂ) g (.inl i) v‖)≤(k:ℝ)+2*(∑j:Fin N,‖g i j‖):=by
  rw [Fintype.sum_sum_type]
  simp only [edgeJacobian,Matrix.of_apply,apply_ite,norm_zero,Finset.sum_ite_eq,
    Finset.sum_ite_eq',mem_univ,ite_true]
  have E:‖(k:ℂ)-∑v:Fin N,g i v‖≤(k:ℝ)+∑j:Fin N,‖g i j‖:=
    (norm_sub_le _ _).trans (by simpa using add_le_add_left (norm_sum_le _ _) (‖(k:ℂ)‖))
  linarith

lemma actual_edge_upper_row_abs_sum(k:ℕ)(g:Fin N→Fin N→ℂ)(i:Fin N):
    (∑v:PairNode N,‖edgeJacobian (k:ℂ) g (.inr i) v‖)≤(k:ℝ)+2*(∑j:Fin N,‖g j i‖):=by
  rw [Fintype.sum_sum_type]
  simp only [edgeJacobian,Matrix.of_apply,apply_ite,norm_zero,Finset.sum_ite_eq,
    Finset.sum_ite_eq',mem_univ,ite_true,norm_neg]
  have E:‖(k:ℂ)+∑v:Fin N,g v i‖≤(k:ℝ)+∑j:Fin N,‖g j i‖:=
    (norm_add_le _ _).trans (by simpa using add_le_add_left (norm_sum_le _ _) (‖(k:ℂ)‖))
  linarith

lemma actual_split_slope_constant_pos(P:actualSplitNaturalParameters A B):
    0<actualSplitSlopeWallConstant A B:=by
  have A0:0<Real.sin A:=Real.sin_pos_of_pos_of_lt_pi P.1 (by linarith [P.2.1,Real.pi_pos])
  have B0:0<Real.sin B:=Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos])
  unfold actualSplitSlopeWallConstant
  positivity

theorem actual_split_paired_logdet_wall_upper(hk:0<k)(P:actualSplitNaturalParameters A B)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B):
    Real.log ‖(edgeJacobian (k:ℂ) (actualSplitPairedSlope A B x δ)).det‖≤
      2*(N:ℝ)*Real.log ((k:ℝ)+2*(N:ℝ)*actualSplitSlopeWallConstant A B)+
        4*(∑i:Fin N,|actualSplitSelfForce A B δ i|):=by
  let g:=actualSplitPairedSlope A B x δ
  let J:=edgeJacobian (k:ℂ) g
  let C:=actualSplitSlopeWallConstant A B
  let B0:ℝ:=(k:ℝ)+2*(N:ℝ)*C
  let r(i:Fin N):ℝ:=|actualSplitSelfForce A B δ i|
  let f:PairNode N→ℝ:=Sum.elim (fun i=>B0*Real.exp (2*r i)) (fun i=>B0*Real.exp (2*r i))
  have C0:0<C:=actual_split_slope_constant_pos P
  have Bpos:0<B0:=add_pos_of_pos_of_nonneg (by exact_mod_cast hk) (by positivity)
  have S(i:Fin N):(∑j:Fin N,‖g i j‖)≤(N:ℝ)*C*Real.exp (2*r i):=by
    calc
      _≤∑j:Fin N,C*Real.exp (2*r i):=
        sum_le_sum fun j _=>actual_split_paired_slope_self_upper A B P x δ OK i j
      _=_:=by simp [nsmul_eq_mul,mul_assoc]
  have T(i:Fin N):(∑j:Fin N,‖g j i‖)≤(N:ℝ)*C*Real.exp (2*r i):=by
    have M:(∑j:Fin N,‖g j i‖)=∑j:Fin N,‖g i j‖:=by
      apply sum_congr rfl
      intro j _
      change ‖actualSplitPairedSlope A B x δ j i‖=‖actualSplitPairedSlope A B x δ i j‖
      rw [actual_split_paired_slope_anti A B x δ i j,norm_neg]
      exact Complex.norm_conj _
    rw [M]
    exact S i
  have R(i:PairNode N):(∑j:PairNode N,‖J i j‖)≤f i:=by
    cases i with
    | inl i=>
      have E:=actual_edge_lower_row_abs_sum k g i
      have U:=S i
      have X:1≤Real.exp (2*r i):=by
        simpa using Real.exp_le_exp.mpr (show 0≤2*r i by unfold r; positivity)
      change (∑j:PairNode N,‖J (.inl i) j‖)≤B0*Real.exp (2*r i)
      change (∑j:PairNode N,‖J (.inl i) j‖)≤_ at E
      dsimp [B0]
      nlinarith [mul_le_mul_of_nonneg_left X (show (0:ℝ)≤k by positivity)]
    | inr i=>
      have E:=actual_edge_upper_row_abs_sum k g i
      have U:=T i
      have X:1≤Real.exp (2*r i):=by
        simpa using Real.exp_le_exp.mpr (show 0≤2*r i by unfold r; positivity)
      change (∑j:PairNode N,‖J (.inr i) j‖)≤B0*Real.exp (2*r i)
      change (∑j:PairNode N,‖J (.inr i) j‖)≤_ at E
      dsimp [B0]
      nlinarith [mul_le_mul_of_nonneg_left X (show (0:ℝ)≤k by positivity)]
  have M:‖J.det‖≤∏i:PairNode N,f i:=
    (matrix_det_row_absolute_sum_bound J).trans
      (prod_le_prod₀ (fun i _=>sum_nonneg fun j _=>norm_nonneg _) (fun i _=>R i))
  have FP(i:PairNode N):0<f i:=by
    cases i <;> exact mul_pos Bpos (Real.exp_pos _)
  have JN:J.det≠0:=by
    intro E
    obtain ⟨v,V,K⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr E
    exact V (actual_strict_edge_action_kernel hk g v
      (actual_split_paired_slope_dissipates A B P x δ OK) K)
  have LM:=Real.log_le_log (norm_pos_iff.mpr JN) M
  rw [Real.log_prod (fun i _=>(FP i).ne'),Fintype.sum_sum_type] at LM
  change Real.log ‖J.det‖≤2*(N:ℝ)*Real.log B0+4*(∑i:Fin N,r i)
  have E(i:Fin N):Real.log (f (.inl i))=Real.log B0+2*r i:=by
    change Real.log (B0*Real.exp (2*r i))=_
    rw [Real.log_mul Bpos.ne' (Real.exp_pos _).ne',Real.log_exp]
  have F(i:Fin N):Real.log (f (.inr i))=Real.log B0+2*r i:=E i
  simp_rw [E,F,sum_add_distrib,←Finset.mul_sum] at LM
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at LM
  linarith

theorem actual_split_physical_logdet_upper_scale(hk:0<k)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B):
    ∃C:ℝ,0≤C∧∀{N:ℕ}(hN:0<N)(S:ActualSplitControlledSaddle N k A B d),
      let x:=actualSplitPhysicalRadialPoint hN S
      Real.log ‖(edgeJacobian (k:ℂ) (actualSplitPairedSlope A B x S.δ)).det‖≤
        2*(N:ℝ)*Real.log ((k:ℝ)+2*(N:ℝ)*actualSplitSlopeWallConstant A B)+
          C*(N:ℝ)*Real.sqrt (N:ℝ):=by
  obtain ⟨C,C0,H⟩:=actual_split_physical_self_force_scale hk P D
  refine ⟨4*C,by positivity,?_⟩
  intro N hN S
  dsimp only
  have B:=actual_split_paired_logdet_wall_upper hk P (actualSplitPhysicalRadialPoint hN S)
    S.δ (actual_split_saddle_allowed S)
  have E:=H hN S
  nlinarith

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_split_physical_logdet_upper_scale
