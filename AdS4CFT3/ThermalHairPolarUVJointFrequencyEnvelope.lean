import AdS4CFT3.ThermalHairPolarUVWindowCoefficients

/-! # Actual UV polynomial remainder on a joint background/radius filter

The physical five-cell exterior UV normalization has an
exact quadratic dependence on frequency. The existing
three sample identities and differentiable remainder at
AdS therefore give one true operator bound M/r under
joint background and radial O(1/r) convergence. This
generalizes the fixed-background frequency window
without changing the actual physical matrix.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

theorem joint_UV_single_column_tail {X:Type*} {F:Filter X}
    (γ lam z:ℂ) (v:Cell) {q:X→Geo} {r:X→ℝ} (H:Tendsto q F (𝓝 ads))
    {K:ℝ} (kp:0≤K) (rate:∀ᶠ w in F,‖q w-ads‖≤K/r w):
    ∃M:ℝ,0≤M∧∀ᶠ w in F,‖residual (q w) γ lam z v‖≤M/r w:=by
  obtain ⟨L,lp,S⟩:=Asymptotics.isBigO_iff'.mp (geometry_differential γ lam z v).isBigO_sub
  refine ⟨L*K,mul_nonneg lp.le kp,?_⟩
  filter_upwards [H.eventually S,rate] with w h e
  have zero:=ultraviolet_fixed γ lam z v
  simp only [zero,sub_zero] at h
  exact h.trans ((mul_le_mul_of_nonneg_left e lp.le).trans_eq (by ring))

theorem joint_UV_all_column_tail {X:Type*} {F:Filter X} (γ lam z:ℂ)
    {q:X→Geo} {r:X→ℝ} (H:Tendsto q F (𝓝 ads)) (R:Tendsto r F atTop)
    {K:ℝ} (kp:0≤K) (rate:∀ᶠ w in F,‖q w-ads‖≤K/r w):
    ∃M:ℝ,0≤M∧∀ᶠ w in F,∀v:Cell,‖residual (q w) γ lam z v‖≤(M/r w)*‖v‖:=by
  choose B bp h using fun i:Fin 5=>joint_UV_single_column_tail γ lam z (Pi.single i 1) H kp rate
  refine ⟨∑i : Fin 5,B i,Finset.sum_nonneg (fun i _=>bp i),?_⟩
  filter_upwards [Filter.eventually_all.mpr h,R.eventually (eventually_gt_atTop (0:ℝ))] with w row rp
  exact five_column_bound (resLinear (q w) γ lam z) B rp bp row

theorem actual_joint_UV_common_frequency_envelope
    {X:Type*} {F:Filter X} (γ lam:ℂ) {q:X→Geo} {r:X→ℝ}
    (H:Tendsto q F (𝓝 ads)) (R:Tendsto r F atTop)
    {K:ℝ} (kp:0≤K) (rate:∀ᶠ w in F,‖q w-ads‖≤K/r w) (T:ℝ):
    ∃M:ℝ,0≤M∧∀ᶠ w in F,∀z:ℂ,‖z‖≤T→∀v:Cell,‖residual (q w) γ lam z v‖≤(M/r w)*‖v‖:=by
  choose k kp' bd using fun i:Fin 3=>joint_UV_all_column_tail γ lam (samplePt i) H R kp rate
  let C:=∑ i:Fin 3,(1+T)^2*k i
  have Cp:0≤C:=Finset.sum_nonneg fun i _=>mul_nonneg (sq_nonneg _) (kp' i)
  refine ⟨C,Cp,?_⟩
  filter_upwards [Filter.eventually_all.mpr bd,R.eventually (eventually_gt_atTop (0:ℝ))] with w rows rp
  intro z hz v
  rw [sampled_remainder]
  calc
    _≤∑ i:Fin 3,‖weights z i • residual (q w) γ lam (samplePt i) v‖:=norm_sum_le ..
    _≤∑ i:Fin 3,(((1+T)^2*k i)/r w)*‖v‖:=by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      exact (mul_le_mul (weight_bound hz i) (rows i v) (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)
    _=_:=by simp [C,div_eq_mul_inv,Finset.sum_mul]

#print axioms actual_joint_UV_common_frequency_envelope
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window

