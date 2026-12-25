import AdS4CFT3.TwistedFlavorPhysicalHandleUpper
/-!
# The power of N in the original genus-three selected handle

The N√N lower pressure and O(N√N log² N) upper bound squeeze the
double-logarithmic exponent to 3/2. This determines its scaling power
without assuming coefficient convergence. The polylogarithmic loss is
explicit and should not be confused with a leading-coefficient result.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

theorem nested_rank_log :
    Tendsto (fun n:ℕ=>Real.log (1+Real.log (n:ℝ))/Real.log n) atTop (𝓝 0) := by
  let x:=fun n:ℕ=>Real.log (n:ℝ)
  have X:Tendsto x atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have y:Tendsto (fun n:ℕ=>Real.log (x n)/x n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp X
  have c:Tendsto (fun n:ℕ=>Real.log 2/x n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop X
  have ub:Tendsto (fun n:ℕ=>(Real.log 2+Real.log (x n))/x n) atTop (𝓝 0) := by
    simpa only [add_zero,add_div] using c.add y
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ub
  · filter_upwards [X.eventually_ge_atTop 1] with n hx
    exact div_nonneg (Real.log_nonneg (by change 1≤1+x n;linarith)) (zero_le_one.trans hx)
  · filter_upwards [X.eventually_ge_atTop 1] with n hx
    have xp:=zero_lt_one.trans_le hx
    apply div_le_div_of_nonneg_right _ xp.le
    change Real.log (1+x n)≤Real.log 2+Real.log (x n)
    rw [←Real.log_mul (by norm_num : (2:ℝ)≠0) xp.ne']
    exact Real.log_le_log (by positivity) (by linarith)

theorem sizeScale_log {n:ℕ} (hn:0<n) : Real.log (sizeScale n)=(3/2)*Real.log (n:ℝ) := by
  have np:0<(n:ℝ):=by exact_mod_cast hn
  rw [sizeScale,Real.log_mul np.ne' (Real.sqrt_pos.mpr np).ne',Real.log_sqrt np.le];ring

theorem squeeze_handle_index (F:ℕ→ℝ) {c C:ℝ} (cp:0<c) (Cp:0<C)
    (lo:∀ᶠ n in atTop,c*sizeScale n≤F n)
    (up:∀ᶠ n in atTop,F n≤C*sizeScale n*logProfile n) :
    Tendsto (fun n:ℕ=>Real.log (F n)/Real.log (n:ℝ)) atTop (𝓝 (3/2)) := by
  have X:Tendsto (fun n:ℕ=>Real.log (n:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have a:Tendsto (fun n:ℕ=>Real.log c/Real.log n+3/2) atTop (𝓝 (3/2)) := by
    have h:Tendsto (fun n:ℕ=>Real.log c/Real.log n) atTop (𝓝 0):=tendsto_const_nhds.div_atTop X
    simpa only [zero_add] using h.add_const (3/2:ℝ)
  have b:Tendsto (fun n:ℕ=>Real.log C/Real.log n+3/2+2*(Real.log (1+Real.log (n:ℝ))/Real.log n))
      atTop (𝓝 (3/2)) := by
    have h:Tendsto (fun n:ℕ=>Real.log C/Real.log n) atTop (𝓝 0):=tendsto_const_nhds.div_atTop X
    simpa only [zero_add,mul_zero,add_zero] using (h.add_const (3/2:ℝ)).add (nested_rank_log.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
  · filter_upwards [lo,eventually_gt_atTop (1:ℕ)] with n h hn
    have np:0<n:=by omega
    have lg:0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast hn)
    have l:=Real.log_le_log (mul_pos cp (scale_pos np)) h
    rw [Real.log_mul cp.ne' (scale_pos np).ne',sizeScale_log np] at l
    apply (le_div_iff₀ lg).mpr
    convert l using 1 <;> field_simp <;> ring
  · filter_upwards [up,lo,eventually_gt_atTop (1:ℕ)] with n u l hn
    have np:0<n:=by omega
    have sc:=scale_pos np
    have lg:0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast hn)
    have lp:0<logProfile n:=zero_lt_one.trans_le (logProfile_one np)
    have fpos:0<F n:=(mul_pos cp sc).trans_le l
    have t:=Real.log_le_log fpos u
    rw [Real.log_mul (mul_pos Cp sc).ne' lp.ne',Real.log_mul Cp.ne' sc.ne',sizeScale_log np,logProfile,Real.log_pow] at t
    apply (div_le_iff₀ lg).mpr
    convert t using 1 <;> push_cast <;> field_simp <;> ring

theorem genuine_handle_rank_power {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (hη:Independent.allowed p η)
    (w:(n:ℕ)→Point n) (S:∀ n,State p (levelTime k hk) η (w n)) :
    Tendsto (fun n:ℕ=>Real.log (Real.log ‖physicalHandle k p η (w n)‖)/Real.log (n:ℝ))
      atTop (𝓝 (3/2)) := by
  let c:=selectedLowerRate p η k/2
  have P:0<selectedLowerRate p η k:=selected_lower_rate_pos (add_pos ha hb)
  have cp:0<c:=by dsimp [c];positivity
  obtain ⟨C,Cp,up⟩:=genuine_selected_handle_upper_rate hk ha hb hη w S
  apply squeeze_handle_index _ cp Cp _ up
  have low:=genuine_selected_handle_lower_rate hk ha hb hη w S (c:=c) (by dsimp [c];linarith)
  filter_upwards [low,eventually_gt_atTop (0:ℕ)] with n h hn
  exact ((lt_div_iff₀ (scale_pos hn)).mp h).le

#print axioms genuine_handle_rank_power
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
