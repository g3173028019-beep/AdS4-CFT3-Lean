import AdS4CFT3.ThermalHairBaldBFPhysicalSchemeEquivalence

/-!
# High angular harmonics cannot support real Robin growth at fixed coupling

At R=1, fixing z≥0 while λ increases makes q grow linearly and the
positive recurrence's finite-index normalized weights tend to zero.
The exact static threshold tends to minus infinity. A compact
hyperbolic surface's standard discrete Laplace spectrum, if supplied
as an unbounded enumerated sequence, therefore has only finitely many
positive harmonics with any positive real scalar growth at fixed κ.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

theorem angular_product_diverges (z : ℝ):Tendsto (fun lam=>productPar lam z) atTop atTop:=by
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [eventually_ge_atTop (4*B-(z+1)^2+1/4)] with lam h
  unfold productPar;linarith

theorem angular_normalized_weight_zero {z : ℝ} (zp : 0≤z) (n : ℕ):
    Tendsto (fun lam=>weighted (cpar z) (productPar lam z) n/logCoefficient (cpar z) (productPar lam z))
      atTop (𝓝 0):=by
  let D:ℝ:=((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)+cpar z)
  have Dp:0<D:=by dsimp [D,cpar];positivity
  have B:Tendsto (fun lam=>D/productPar lam z) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,Function.comp_def] using (tendsto_inv_atTop_zero.comp (angular_product_diverges z)).const_mul D
  apply squeeze_zero' _ _ B
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with lam lp
    have p:=physical_params lp zp
    exact div_nonneg (weighted_positive (by linarith [p.1]) p.2 n).le (logCoefficient_positive p.1 p.2).le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with lam lp
    let q:=productPar lam z
    let c:=cpar z
    let K:=logCoefficient c q
    have p:=physical_params lp zp
    have w:0<weighted c q n:=weighted_positive (by linarith [p.1]) p.2 n
    have kp:0<K:=logCoefficient_positive p.1 p.2
    have a:=coefficient_bound p.1 p.2 (n+1)
    rw [weighted] at a
    have e:weighted c q n*q/D≤K:=by
      change weighted c q n*(1+q/D)≤K at a
      rw [mul_add,mul_one,←mul_div_assoc] at a
      linarith
    apply (div_le_div_iff₀ kp p.2).mpr
    exact (div_le_iff₀ Dp).mp e |>.trans_eq (mul_comm K D)

theorem angular_inverse_K_zero {z : ℝ} (zp : 0≤z):
    Tendsto (fun lam=>(logCoefficient (cpar z) (productPar lam z))⁻¹) atTop (𝓝 0):=by
  have H:Tendsto (fun lam=>cpar z/productPar lam z) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,Function.comp_def] using (tendsto_inv_atTop_zero.comp (angular_product_diverges z)).const_mul (cpar z)
  apply squeeze_zero' _ _ H
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with lam lp
    exact inv_nonneg.mpr (logCoefficient_positive (physical_params lp zp).1 (physical_params lp zp).2).le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with lam lp
    have p:=physical_params lp zp
    have a:=coefficient_bound p.1 p.2 0
    dsimp [weighted] at a
    have cp:0<cpar z:=by linarith [p.1]
    exact (inv_le_inv₀ (logCoefficient_positive p.1 p.2) (div_pos p.2 cp)).mpr a |>.trans_eq (by rw [inv_div])

theorem angular_normalized_deficit_diverges {z : ℝ} (zp : 0≤z):
    Tendsto (fun lam=>∑'n : ℕ,normalizedDeficit lam z n) atTop atTop:=by
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨N,hN⟩:=((tendsto_atTop.mp harmonic_diverges (2*B))).exists
  have U:∀n∈Finset.range N,∀ᶠ lam in atTop,weighted (cpar z) (productPar lam z) n/logCoefficient (cpar z) (productPar lam z)≤1/2:=by
    intro n hn
    exact (angular_normalized_weight_zero zp n).eventually (Iic_mem_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [eventually_gt_atTop (0:ℝ),(eventually_all_finset (Finset.range N)).mpr U] with lam lp h
  have S:=normalized_deficit_summable lp zp
  calc B≤(1/2)*(∑n∈Finset.range N,1/((n+1:ℕ):ℝ)):=by linarith
    _=∑n∈Finset.range N,(1/2:ℝ)/((n+1:ℕ):ℝ):=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro n hn;ring
    _≤∑n∈Finset.range N,normalizedDeficit lam z n:=by
      apply Finset.sum_le_sum
      intro n hn;unfold normalizedDeficit
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [h n hn]
    _≤_:=S.sum_le_tsum _ (fun n _=>normalized_deficit_nonnegative lp zp n)

theorem angular_response_atBot {z : ℝ} (zp : 0≤z) (μ : ℝ):
    Tendsto (fun lam=>couplingRatio lam μ z) atTop atBot:=by
  apply tendsto_atBot.mpr;intro b
  have A:∀ᶠ lam in atTop,(logCoefficient (cpar z) (productPar lam z))⁻¹≤1:=
    (angular_inverse_K_zero zp).eventually (Iic_mem_nhds (by norm_num : (0:ℝ)<1))
  have B:=tendsto_atTop.mp (angular_normalized_deficit_diverges zp) (1+2*log μ-2*b)
  filter_upwards [eventually_gt_atTop (0:ℝ),A,B] with lam lp a b'
  have e:=growth_ratio_exact lp zp
  unfold couplingRatio growthB growthK
  have j:finiteCoefficient (cpar z) (productPar lam z)/(2*logCoefficient (cpar z) (productPar lam z))=
      (1/2)*(finiteCoefficient (cpar z) (productPar lam z)/logCoefficient (cpar z) (productPar lam z)):=by ring
  rw [j,e];linarith

theorem sufficiently_high_angular_modes_real_stable {μ κ : ℝ} (mp : 0<μ):
    ∃L>0,∀lam≥L,∀z≥0,IsEmpty (RegularPhysicalMode lam z μ κ):=by
  have h:∀ᶠ lam in atTop,couplingRatio lam μ 0<κ:=
    (angular_response_atBot le_rfl μ).eventually (eventually_lt_atBot κ)
  obtain ⟨L,hL⟩:=eventually_atTop.mp h
  refine ⟨max L 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun lam p=>?_⟩
  have lp:0<lam:=lt_of_lt_of_le zero_lt_one ((le_max_right L 1).trans p)
  exact real_axis_above_threshold_empty lp mp (hL lam ((le_max_left L 1).trans p))

#print axioms angular_response_atBot
#print axioms sufficiently_high_angular_modes_real_stable
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
