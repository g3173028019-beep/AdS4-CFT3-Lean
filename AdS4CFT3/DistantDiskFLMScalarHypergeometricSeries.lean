import AdS4CFT3.DistantDiskFLMScalarHypergeometricConvergence

/-! Actual derivative jets of the convergent Gauss series. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen
theorem series_term_d (d : ℝ) (j n : ℕ) (w : ℝ) :
    HasDerivAt (fun x=>seriesJet d j (n+1)*x^(n+1)) (seriesJet d (j+1) n*w^n) w := by
  apply (((hasDerivAt_id' w).fun_pow (n+1)).const_mul _).congr_deriv
  simp only [seriesJet,Nat.add_sub_cancel]; push_cast; ring

set_option maxHeartbeats 750000 in
theorem hyper_derivative {d : ℝ} (D : 1/2<d) (j : ℕ) {w : ℝ} (W : |w|<1) :
    HasDerivAt (hyperSeries d j) (hyperSeries d (j+1) w) w := by
  let ρ:ℝ:=(|w|+1)/2
  have P:0<ρ:=by unfold ρ; linarith only [abs_nonneg w]
  have U:ρ<1:=by unfold ρ; linarith only [W]
  have V:|w|<ρ:=by unfold ρ; linarith only [W]
  have W0 : w∈Ioo (-ρ) ρ:=abs_lt.mp V
  have Z0 : (0:ℝ)∈Ioo (-ρ) ρ:=⟨neg_neg_of_pos P,P⟩
  have major:=jet_majorant D (j+1) P.le U
  have J : HasDerivAt (fun x:ℝ=>∑'n:ℕ,seriesJet d j (n+1)*x^(n+1)) (hyperSeries d (j+1) w) w := by
    apply hasDerivAt_tsum_of_isPreconnected major isOpen_Ioo isPreconnected_Ioo
      (fun n x _=>series_term_d d j n x) _ Z0
      ((series_summable D j (by norm_num:|(0:ℝ)|<1)).comp_injective Nat.succ_injective) W0
    intro n x X
    rw [norm_mul,norm_pow,Real.norm_eq_abs x]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr X).le _) (norm_nonneg _)
  apply (J.const_add (seriesJet d j 0)).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds W] with x X
  have B:=series_summable D j X
  unfold hyperSeries; rw [tsum_eq_zero_add' (B.comp_injective Nat.succ_injective)]; simp

theorem hyper_at_zero (d : ℝ) : hyperSeries d 0 0=1 := by
  unfold hyperSeries; rw [tsum_eq_single 0]
  · simp [coefficient,seriesJet]
  · intro n N; simp [zero_pow N]


#print axioms hyper_derivative
#print axioms hyper_at_zero
end AdS4CFT3.DistantDiskFLM.ScalarGreen
