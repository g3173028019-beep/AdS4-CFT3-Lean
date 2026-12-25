import AdS4CFT3.ThermalHairHomogeneousActualStrongBFFamily
import AdS4CFT3.ThermalHairHomogeneousOpticalInitialUniqueness
import AdS4CFT3.ThermalHairHomogeneousCanonicalJostData
import AdS4CFT3.ThermalHairHomogeneousBFNormalLimit
import AdS4CFT3.ThermalHairHomogeneousStaticCrossWronskian

/-!
# The actual homogeneous BF terminal pair cannot both vanish

For the true integrable resonance-subtracted BF system, two zero
terminal values imply zero data at every sufficiently large
radius. The lower quadratic-norm differential estimate gives a
nondecreasing positive integrating factor E exp(-4C/r), whose
limit is zero. Thus both subtracted BF variables are zero,
and the actual optical pair vanishes there. The already checked
true exterior ODE initial uniqueness extends zero throughout
the connected exterior. A nonzero regular advanced normalization
therefore has no dark common alpha=beta=0 source zero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate Polar.UniformBoundary
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem two_trace_zero_terminal_unique {a C:ℝ} (ap:0<a) (Cp:0≤C)
    {f n jf jn:ℝ→ℂ}
    (F:∀r≥a,HasDerivAt f (jf r) r)
    (N:∀r≥a,HasDerivAt n (jn r) r)
    (B:∀r≥a,‖jf r‖≤C/r^2*(‖f r‖+‖n r‖)∧‖jn r‖≤C/r^2*(‖f r‖+‖n r‖))
    (f0:Tendsto f atTop (𝓝 0)) (n0:Tendsto n atTop (𝓝 0)):
    ∀r≥a,f r=0∧n r=0:=by
  let E:=fun r=>Complex.normSq (f r)+Complex.normSq (n r)
  let Q:=fun r=>2*((conj (f r)*jf r).re+(conj (n r)*jn r).re)
  have J(r:ℝ)(hr:a≤r):HasDerivAt E (Q r) r:=by
    apply ((homogeneous_normSq_jet (F r hr)).add (homogeneous_normSq_jet (N r hr))).congr_deriv
    unfold Q
    ring
  have lower(r:ℝ)(hr:a≤r):-(4*C/r^2)*E r≤Q r:=by
    have q:=pair_norm_sq_upper (C/r^2) (by positivity) (f r) (n r) (-jf r) (-jn r)
      (by simpa only [norm_neg] using (B r hr).1)
      (by simpa only [norm_neg] using (B r hr).2)
    rw [mul_neg,mul_neg,Complex.neg_re,Complex.neg_re] at q
    unfold E Q
    rw [show 4*C/r^2=4*(C/r^2) by ring]
    linarith only [q]
  let W:=fun r=>E r*Real.exp (-4*C/r)
  have Wj(r:ℝ)(hr:a≤r):HasDerivAt W (Real.exp (-4*C/r)*(Q r+(4*C/r^2)*E r)) r:=by
    have rp:=ap.trans_le hr
    have inv:HasDerivAt (fun t:ℝ=> -4*C/t) (4*C/r^2) r:=by
      apply ((hasDerivAt_const r (-4*C)).div (hasDerivAt_id' r) rp.ne').congr_deriv
      ring
    apply ((J r hr).fun_mul inv.exp).congr_deriv
    ring
  have mono:MonotoneOn W (Ici a):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici a)
      (fun r hr=>(Wj r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ici] at hr
      exact (Wj r hr.le).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(Wj r hr.le).deriv]
      exact mul_nonneg (Real.exp_nonneg _) (by linarith [lower r hr.le])
  have E0:Tendsto E atTop (𝓝 0):=by
    simpa only [E,Function.comp_def,Complex.normSq_zero,zero_add] using
      (Complex.continuous_normSq.continuousAt.tendsto.comp f0).add
        (Complex.continuous_normSq.continuousAt.tendsto.comp n0)
  have exp0:Tendsto (fun r:ℝ=>Real.exp (-4*C/r)) atTop (𝓝 1):=by
    have Q0:Tendsto (fun r:ℝ=>-4*C/r) atTop (𝓝 0):=by
      simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (-4*C)
    simpa only [Function.comp_def,Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp Q0
  have W0:Tendsto W atTop (𝓝 0):=by simpa only [W,zero_mul] using E0.mul exp0
  intro r hr
  have w:W r≤0:=by
    apply ge_of_tendsto W0
    filter_upwards [eventually_ge_atTop r] with t rt
    exact mono hr (hr.trans rt) rt
  have e:E r=0:=le_antisymm (nonpos_of_mul_nonpos_left w (Real.exp_pos _))
    (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  unfold E at e
  exact ⟨Complex.normSq_eq_zero.mp (by nlinarith [Complex.normSq_nonneg (f r),Complex.normSq_nonneg (n r)]),
    Complex.normSq_eq_zero.mp (by nlinarith [Complex.normSq_nonneg (f r),Complex.normSq_nonneg (n r)])⟩

theorem actual_homogeneous_BF_zero_pair_excludes_nonzero_mode {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} {ψ η:ℝ→ℂ}
    (H:RealOpticalMasterRows P.R z P.s (actualHomogeneousPotential P) ψ η)
    (BF:HomogeneousBFTrace P.mu P.s ψ η 0 0):
    ∀r>P.R,ψ r=0∧η r=0:=by
  obtain ⟨C,a,Cp,ap,row⟩:=actual_homogeneous_subtracted_row_uniform_bound B T ‖z‖ (norm_nonneg _)
  have a0:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt ap)
  have ar:P.R<a:=(le_max_left P.R 1).trans_lt ap
  let f:=homogeneousBFSubtracted P.mu P.s ψ η
  let n:=homogeneousBFNormal P.s ψ η
  have F(r:ℝ)(hr:a≤r):HasDerivAt f (subtractedValueRow P z f n r) r:=
    (actual_homogeneous_subtracted_BF_rows B H (ar.trans_le hr)).1
  have N(r:ℝ)(hr:a≤r):HasDerivAt n (subtractedSlopeRow P z f n r) r:=
    (actual_homogeneous_subtracted_BF_rows B H (ar.trans_le hr)).2
  have Bounded(r:ℝ)(hr:a≤r):‖subtractedValueRow P z f n r‖≤C/r^2*(‖f r‖+‖n r‖)∧
    ‖subtractedSlopeRow P z f n r‖≤C/r^2*(‖f r‖+‖n r‖):=row r hr z le_rfl _ _
  have f0:Tendsto f atTop (𝓝 0):=physical_BF_log_subtracted_normal_limit BF
  have n0:Tendsto n atTop (𝓝 0):=actual_homogeneous_BF_normal_limit B.mupos BF
  obtain ⟨fa,na⟩:=two_trace_zero_terminal_unique a0 Cp F N Bounded f0 n0 a le_rfl
  unfold f homogeneousBFSubtracted at fa
  change homogeneousBFNormal P.s ψ η a=0 at na
  rw [na,mul_zero,sub_zero] at fa
  unfold homogeneousBFValue at fa
  have pa:ψ a=0:=(mul_eq_zero.mp fa).resolve_left (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr a0).ne')
  unfold homogeneousBFNormal homogeneousBFValue at na
  simp only [pa,mul_zero,zero_div,add_zero] at na
  have rn:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr a0.ne'
  have sn:(P.s a:ℂ)≠0:=B.geom.nonzeroSpeed a ar
  have srn:(Real.sqrt a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr a0).ne'
  have qa:η a=0:=(mul_eq_zero.mp na).resolve_left (div_ne_zero (mul_ne_zero rn srn) sn)
  exact real_optical_zero_initial_unique ar H T.speed
    (fun r hr=>(T.speedCont r hr).continuousWithinAt) (actual_homogeneous_potential_continuous B) ⟨pa,qa⟩

theorem ActualHomogeneousJostData.actual_no_common_BF_source_zero
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace):
    ¬(J.α z=0∧J.β z=0):=by
  intro ⟨a,b⟩
  have BF:=J.physical_BF B T zp
  rw [a,b] at BF
  have F:=actual_homogeneous_BF_zero_pair_excludes_nonzero_mode B T (J.real_rows B T zp) BF
  obtain ⟨r,hr,ne⟩:=homogeneous_normalized_nonzero (J.physical_rows B T zp).2
    (Complex.ofReal_ne_zero.mpr T.radius.ne')
  exact ne (F r hr).1

#print axioms two_trace_zero_terminal_unique
#print axioms ActualHomogeneousJostData.actual_no_common_BF_source_zero
end AdS4CFT3.Scalar.Thermal.Homogeneous
