import AdS4CFT3.ThermalHairHomogeneousPhysicalBFEulerSystem

/-!
# Finite-hair homogeneous Dirichlet upper bound from the true BF deformation

This is a genuine energy argument in the exceptional constant scalar
harmonic sector. Define X=sqrt(r) psi, N=r X', m=S/r²,
and W=m N. Their exact Euler system gives W'=(z²+Udef)X/(rS).
For real growing z, the radial derivative of Re(conj X W)
is the sum of a nonnegative kinetic term and the deformed potential
term. Strong homogeneous Dirichlet BF data and a regular growing
horizon make both boundary currents zero. Hence the global finite
lower bound Udef≥-C excludes every real growth z satisfying z²>C.
A Robin endpoint needs its own finite boundary term, and no
unconditional stability claim follows from this argument.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def homogeneousBFWeightedNormal (s:ℝ→ℝ) (ψ η:ℝ→ℂ) (r:ℝ):ℂ:=
  (s r:ℂ)/(r:ℂ)^2*homogeneousBFNormal s ψ η r

theorem actual_homogeneous_weighted_normal_readout {r:ℝ} (rp:0<r)
    {s:ℝ→ℝ} (sp:s r≠0) (ψ η:ℝ→ℂ):
    homogeneousBFWeightedNormal s ψ η r=
      (Real.sqrt r:ℂ)/(r:ℂ)*η r+(s r:ℂ)/(r:ℂ)^2*(homogeneousBFValue ψ r/2):=by
  unfold homogeneousBFWeightedNormal homogeneousBFNormal
  field_simp [Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr sp] <;> ring

theorem actual_homogeneous_weighted_normal_jet (B:WeylBackground P)
    {z:ℂ} {ψ η:ℝ→ℂ}
    (H:RealOpticalMasterRows P.R z P.s (actualHomogeneousPotential P) ψ η)
    {r:ℝ} (hr:P.R<r):
    HasDerivAt (homogeneousBFWeightedNormal P.s ψ η)
      ((z^2+(actualHomogeneousDeformedPotential P r:ℂ))/((r:ℂ)*(P.s r:ℂ))*
        homogeneousBFValue ψ r) r:=by
  have rp:=B.exterior.radius.trans hr
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have sn:(P.s r:ℂ)≠0:=B.geom.nonzeroSpeed r hr
  have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have S:HasDerivAt (fun t:ℝ=>(P.s t:ℂ)) (deriv (realLift P.s) r) r:=
    (B.geom.speed r hr).differentiableAt.hasDerivAt
  have J:=((S.div (I.pow 2) (pow_ne_zero 2 rn)).fun_mul (actual_homogeneous_BF_euler_rows B H hr).2)
  apply J.congr_deriv
  rw [actual_homogeneous_euler_drift_readout B hr]
  unfold homogeneousBFMassRow
  simp only [Pi.pow_apply,Pi.div_apply]
  field_simp [rn,sn] <;> ring

def homogeneousBFEnergyCurrent (s:ℝ→ℝ) (ψ η:ℝ→ℂ) (r:ℝ):ℝ:=
  (conj (homogeneousBFValue ψ r)*homogeneousBFWeightedNormal s ψ η r).re

theorem actual_homogeneous_BF_energy_jet (B:WeylBackground P)
    {n:ℝ} {ψ η:ℝ→ℂ}
    (H:RealOpticalMasterRows P.R (n:ℂ) P.s (actualHomogeneousPotential P) ψ η)
    {r:ℝ} (hr:P.R<r):
    HasDerivAt (homogeneousBFEnergyCurrent P.s ψ η)
      (P.s r/r^3*Complex.normSq (homogeneousBFNormal P.s ψ η r)+
        (n^2+actualHomogeneousDeformedPotential P r)/(r*P.s r)*
          Complex.normSq (homogeneousBFValue ψ r)) r:=by
  have rp:=B.exterior.radius.trans hr
  have sn:(P.s r:ℝ)≠0:=Complex.ofReal_ne_zero.mp (B.geom.nonzeroSpeed r hr)
  have X:=(actual_homogeneous_BF_euler_rows B H hr).1
  have W:=actual_homogeneous_weighted_normal_jet B H hr
  have J:=X.star.fun_mul W
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r J).congr_deriv
  unfold homogeneousBFWeightedNormal
  simp [Complex.star_def,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,
    Complex.conj_re,Complex.conj_im,Complex.normSq_apply,Complex.sq_norm,←Complex.ofReal_pow]
  field_simp [rp.ne',sn] <;> ring

theorem homogeneous_BF_dirichlet_energy_uv {μ:ℝ} (mp:0<μ) {s:ℝ→ℝ}
    {ψ η:ℝ→ℂ} {β:ℂ} (B:HomogeneousBFTrace μ s ψ η 0 β)
    (S:Tendsto (fun r=>s r/r^2) atTop (𝓝 1)):
    Tendsto (homogeneousBFEnergyCurrent s ψ η) atTop (𝓝 0):=by
  have X:Tendsto (homogeneousBFValue ψ) atTop (𝓝 β):=by simpa only [mul_zero,sub_zero] using B.response
  let N:=homogeneousBFNormal s ψ η
  let L:=dynBFLog μ
  have sc:Scale L dynBFWeight:=(actual_BF_boundary_weight mp).toScale
  have NL:Tendsto (fun r=>L r*N r) atTop (𝓝 0):=by simpa only [sub_zero] using B.normal
  have n:Tendsto N atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>L r*N r*(L r)⁻¹) atTop (𝓝 0)
      by simpa only [zero_mul] using NL.mul sc.inverse).congr'
    filter_upwards [sc.nonzero] with r ne
    field_simp [ne]
  have m:Tendsto (fun r:ℝ=>(s r:ℂ)/(r:ℂ)^2) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).comp S
  have W:Tendsto (homogeneousBFWeightedNormal s ψ η) atTop (𝓝 0):=by
    change Tendsto (fun r=>(s r:ℂ)/(r:ℂ)^2*N r) _ _
    simpa only [mul_zero] using m.mul n
  have e:=Complex.continuous_re.continuousAt.tendsto.comp
    ((Complex.continuous_conj.continuousAt.tendsto.comp X).mul W)
  change Tendsto (fun r=>(conj (homogeneousBFValue ψ r)*homogeneousBFWeightedNormal s ψ η r).re) _ _
  simpa only [Function.comp_def,mul_zero,Complex.zero_re] using e

theorem homogeneous_growing_energy_tip {R:ℝ} (rp:0<R) {n:ℝ} (np:0<n)
    {s τ:ℝ→ℝ} {ψ η b c:ℝ→ℂ} {bH cH:ℂ}
    (T:HomogeneousAdvancedTrace R s τ (n:ℂ) ψ η b c bH cH)
    (st:Tendsto s (𝓝[>]R) (𝓝 0))
    (sn:∀r>R,s r≠0) (opt:Tendsto τ (𝓝[>]R) atBot):
    Tendsto (homogeneousBFEnergyCurrent s ψ η) (𝓝[>]R) (𝓝 0):=by
  have h:=actual_optical_factor_zero opt (show 0<(n:ℂ).re from np)
  have v:Tendsto ψ (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>Complex.exp ((n:ℂ)*(τ r:ℂ))*b r) (𝓝[>]R) (𝓝 0)
      by simpa only [zero_mul] using h.mul T.size).congr'
    exact T.field.mono (fun _ e=>e.symm)
  have s0:Tendsto (fun r=>(s r:ℂ)) (𝓝[>]R) (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp st
  have η0:Tendsto η (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>Complex.exp ((n:ℂ)*(τ r:ℂ))*((n:ℂ)*b r+(s r:ℂ)*c r))
      (𝓝[>]R) (𝓝 0) by simpa only [zero_mul] using h.mul ((T.size.const_mul (n:ℂ)).add (s0.mul T.gradient))).congr'
    exact T.normal.mono (fun _ e=>e.symm)
  have rad:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp nhdsWithin_le_nhds
  have sqr:Tendsto (fun r:ℝ=>(Real.sqrt r:ℂ)) (𝓝[>]R) (𝓝 (Real.sqrt R:ℂ)):=
    ((Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have rn:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have X:Tendsto (homogeneousBFValue ψ) (𝓝[>]R) (𝓝 0):=by
    change Tendsto (fun r=>(Real.sqrt r:ℂ)*ψ r) _ _
    simpa only [mul_zero] using sqr.mul v
  have W:Tendsto (homogeneousBFWeightedNormal s ψ η) (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>(Real.sqrt r:ℂ)/(r:ℂ)*η r+
      (s r:ℂ)/(r:ℂ)^2*(homogeneousBFValue ψ r/2)) (𝓝[>]R) (𝓝 0)
      by simpa only [Pi.div_apply,zero_div,zero_mul,mul_zero,zero_add] using
        ((sqr.div rad rn).mul η0).add ((s0.div (rad.pow 2) (pow_ne_zero 2 rn)).mul (X.div_const 2))).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (actual_homogeneous_weighted_normal_readout (rp.trans hr) (sn r hr) ψ η).symm
  have e:=Complex.continuous_re.continuousAt.tendsto.comp
    ((Complex.continuous_conj.continuousAt.tendsto.comp X).mul W)
  change Tendsto (fun r=>(conj (homogeneousBFValue ψ r)*homogeneousBFWeightedNormal s ψ η r).re) _ _
  simpa only [Function.comp_def,mul_zero,Complex.zero_re] using e

theorem actual_homogeneous_Dirichlet_excludes_large_growth (B:WeylBackground P)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {τ:ℝ→ℝ} (clock:∀r>P.R,HasDerivAt τ (1/P.s r) r)
    {n C:ℝ} (np:0<n) (nc:C<n^2)
    (lower:∀r>P.R,-C≤actualHomogeneousDeformedPotential P r)
    {ψ η b c:ℝ→ℂ} {β bH cH:ℂ}
    (H:RealOpticalMasterRows P.R (n:ℂ) P.s (actualHomogeneousPotential P) ψ η)
    (BF:HomogeneousBFTrace P.mu P.s ψ η 0 β)
    (A:HomogeneousAdvancedTrace P.R P.s τ (n:ℂ) ψ η b c bH cH):
    ∀r>P.R,ψ r=0∧η r=0:=by
  obtain ⟨sl,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have opt:=true_nonextremal_optical_clock_atBot T.gravity T.speed T.speedRatio clock
  have tip:=homogeneous_growing_energy_tip T.radius np A sl (fun r hr=>(T.speed r hr).ne') opt
  have S:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 1
  have uv:=homogeneous_BF_dirichlet_energy_uv B.mupos BF S
  let F:=homogeneousBFEnergyCurrent P.s ψ η
  have J(r:ℝ)(hr:P.R<r):HasDerivAt F
      (P.s r/r^3*Complex.normSq (homogeneousBFNormal P.s ψ η r)+
      (n^2+actualHomogeneousDeformedPotential P r)/(r*P.s r)*
        Complex.normSq (homogeneousBFValue ψ r)) r:=actual_homogeneous_BF_energy_jet B H hr
  have pos(r:ℝ)(hr:P.R<r):0<(n^2+actualHomogeneousDeformedPotential P r)/(r*P.s r):=
    div_pos (by linarith [lower r hr]) (mul_pos (T.radius.trans hr) (T.speed r hr))
  have nonneg(r:ℝ)(hr:P.R<r):0≤P.s r/r^3*Complex.normSq (homogeneousBFNormal P.s ψ η r):=
    mul_nonneg (div_nonneg (T.speed r hr).le (pow_nonneg (T.radius.trans hr).le _)) (Complex.normSq_nonneg _)
  have mono:MonotoneOn F (Ioi P.R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi P.R) (fun r hr=>(J r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ioi] at hr
      exact (J r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      rw [(J r hr).deriv]
      exact add_nonneg (nonneg r hr) (mul_nonneg (pos r hr).le (Complex.normSq_nonneg _))
  have zero(r:ℝ)(hr:P.R<r):F r=0:=by
    apply le_antisymm
    · apply ge_of_tendsto uv
      filter_upwards [eventually_gt_atTop r] with t rt
      exact mono hr (hr.trans rt) rt.le
    · apply le_of_tendsto tip
      filter_upwards [Ioo_mem_nhdsGT hr] with t ht
      exact mono ht.1 hr ht.2.le
  have field(r:ℝ)(hr:P.R<r):ψ r=0:=by
    have D:HasDerivAt F 0 r:=(hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with t ht;exact zero t ht)
    have e:=(J r hr).unique D
    have v:(n^2+actualHomogeneousDeformedPotential P r)/(r*P.s r)*
        Complex.normSq (homogeneousBFValue ψ r)=0:=by
      nlinarith [nonneg r hr,mul_nonneg (pos r hr).le (Complex.normSq_nonneg (homogeneousBFValue ψ r))]
    have X:=Complex.normSq_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (pos r hr).ne')
    unfold homogeneousBFValue at X
    exact (mul_eq_zero.mp X).resolve_left (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (T.radius.trans hr)).ne')
  intro r hr
  have D:HasDerivAt ψ 0 r:=(hasDerivAt_const r (0:ℂ)).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hr] with t ht;exact field t ht)
  have e:=(H.field r hr).unique D
  exact ⟨field r hr,(div_eq_zero_iff.mp e).resolve_right (Complex.ofReal_ne_zero.mpr (T.speed r hr).ne')⟩

#print axioms actual_homogeneous_weighted_normal_jet
#print axioms actual_homogeneous_BF_energy_jet
#print axioms actual_homogeneous_Dirichlet_excludes_large_growth
end AdS4CFT3.Scalar.Thermal.Homogeneous
