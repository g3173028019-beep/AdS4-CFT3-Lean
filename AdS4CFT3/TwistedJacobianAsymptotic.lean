import AdS4CFT3.TwistedJacobianDet
/-! # Subextensive two-sided Jacobian contribution on the explicit trial
The normalized logarithm of the absolutely valued nonsingular finite
Jacobian tends to zero, for either sign of its genus power. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Filter
open scoped Topology
theorem log_abs_det_bound {N:ℕ}(hN:0<N):
    |Real.log ‖(J N).det‖|≤2*N*(Real.log (2*polyC)+9*Real.log ((N:ℝ)+1)):=by
  have ⟨h1,h2⟩:=two_sided hN
  have hp:0<‖(J N).det‖:=norm_pos_iff.mpr (isUnit_iff_ne_zero.mp (J_unit N))
  have hc:0<polyC:=by unfold polyC;positivity
  have hn:0<(N:ℝ)+1:=by positivity
  have h:Real.log (detEnvelope N)=2*N*(Real.log (2*polyC)+9*Real.log ((N:ℝ)+1)):=by
    unfold detEnvelope;rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow];push_cast;ring
  rw [←h];apply abs_le.mpr
  have e:=Real.log_le_log (inv_pos.mpr hp) h2
  rw [Real.log_inv] at e;exact ⟨by linarith,Real.log_le_log hp h1⟩
private theorem log_mesh:Tendsto (fun N:ℕ=>Real.log ((N:ℝ)+1)/Real.sqrt N) atTop (𝓝 0):=by
  have hs:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hz:Tendsto (fun N:ℕ=>Real.log (N:ℝ)/Real.sqrt N) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r:=1/(2:ℝ)) (by norm_num)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have e:=((tendsto_const_nhds (x:=Real.log 2)).div_atTop hs).add hz;rw [add_zero] at e
  apply squeeze_zero' (.of_forall (fun N=>div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])) (Real.sqrt_nonneg _))) _ e
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N H
  have hn:1≤(N:ℝ):=by exact_mod_cast H
  have hn0:0<(N:ℝ):=by exact_mod_cast H
  change Real.log ((N:ℝ)+1)/Real.sqrt N≤Real.log 2/Real.sqrt N+Real.log N/Real.sqrt N
  rw [←add_div,←Real.log_mul (by norm_num) hn0.ne']
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) (by positivity)
theorem log_rank_over_sqrt:Tendsto (fun N:ℕ=>Real.log ((N:ℝ)+1)/Real.sqrt N) atTop (𝓝 0):=log_mesh
theorem determinant_negligible:
    Tendsto (fun N:ℕ=>Real.log ‖(J N).det‖/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  have hs:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have e:=(((tendsto_const_nhds (x:=Real.log (2*polyC))).div_atTop hs).add (log_mesh.const_mul 9)).const_mul 2
  simp only [mul_zero,add_zero] at e
  apply squeeze_zero_norm' _ e
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N H
  have hn:0<(N:ℝ):=by exact_mod_cast H
  have hs':0<Real.sqrt N:=Real.sqrt_pos.2 hn
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos hn hs')]
  calc
    _≤(2*N*(Real.log (2*polyC)+9*Real.log ((N:ℝ)+1)))/(N*Real.sqrt N):=div_le_div_of_nonneg_right (log_abs_det_bound H) (by positivity)
    _=_:=by dsimp only [Function.comp_def];field_simp
theorem genus_power_negligible (g:ℕ):
    Tendsto (fun N:ℕ=>((g:ℝ)-1)*Real.log ‖(J N).det‖/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  simpa only [mul_zero,mul_div_assoc] using determinant_negligible.const_mul ((g:ℝ)-1)
#print axioms determinant_negligible
end AdS4CFT3.Twisted.AlgebraicBethe

