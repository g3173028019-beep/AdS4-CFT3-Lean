import AdS4CFT3.ThermalHairHomogeneousAbsorption
import AdS4CFT3.ThermalHairHomogeneousCanonicalJostData

/-!
# Actual homogeneous Weyl susceptibility has the strict anti-Herglotz sign

For Re z>0, the true growing-horizon scalar imaginary current
starts at zero. Multiplying its radial derivative by Im(z²)
shows a strictly positive endpoint flux for any nonzero normalised
mode with Im z≠0. The actual strong BF coefficients convert the
endpoint to Im(conj beta alpha). Thus Im(z) Im(beta/alpha)<0
away from the real axis, with no sign assumption on the real
homogeneous potential. On the positive real growth axis the
current is conserved and vanishes, making the Dirichlet-free
Weyl ratio real without an extra global real-solution premise.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem homogeneous_current_strict_endpoint_sign
    {R:ℝ} {s U:ℝ→ℝ} {z:ℂ} {ψ η:ℝ→ℂ} {q:ℝ}
    (H:RealOpticalMasterRows R z s U ψ η)
    (sp:∀r>R,0<s r) (zi:(z^2).im≠0)
    (tip:Tendsto (homogeneousCurrent ψ η) (𝓝[>]R) (𝓝 0))
    (uv:Tendsto (homogeneousCurrent ψ η) atTop (𝓝 q))
    (nonzero:∃r>R,ψ r≠0):
    0<(z^2).im*q:=by
  let F:=fun r=>(z^2).im*homogeneousCurrent ψ η r
  have D(r:ℝ)(hr:R<r):HasDerivAt F ((z^2).im^2/(s r)*Complex.normSq (ψ r)) r:=by
    convert (scalar_optical_current_jet H hr (sp r hr).ne').const_mul ((z^2).im) using 1 <;> ring
  have mono:MonotoneOn F (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R) (fun r hr=>(D r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ioi] at hr
      exact (D r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      rw [(D r hr).deriv]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (sp r hr).le) (Complex.normSq_nonneg _)
  have L:Tendsto F (𝓝[>]R) (𝓝 0):=by simpa only [F,mul_zero] using tip.const_mul ((z^2).im)
  have Hq:Tendsto F atTop (𝓝 ((z^2).im*q)):=uv.const_mul ((z^2).im)
  have pos(r:ℝ)(hr:R<r):0≤F r:=by
    apply le_of_tendsto L
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    exact mono ht.1 hr ht.2.le
  have above(r:ℝ)(hr:R<r):F r≤(z^2).im*q:=by
    apply ge_of_tendsto Hq
    filter_upwards [eventually_gt_atTop r] with t ht
    exact mono hr (hr.trans ht) ht.le
  obtain ⟨r,hr,ne⟩:=nonzero
  have lower:0≤(z^2).im*q:=(pos r hr).trans (above r hr)
  by_contra! bad
  have zero:(z^2).im*q=0:=le_antisymm bad lower
  have q0:q=0:=(mul_eq_zero.mp zero).resolve_left zi
  rw [q0] at uv
  exact ne (homogeneous_offaxis_zero_current_exclusion H sp zi tip uv r hr).1

theorem homogeneous_current_zero_for_real_growth
    {R:ℝ} {s U:ℝ→ℝ} {n q:ℝ} {ψ η:ℝ→ℂ}
    (H:RealOpticalMasterRows R (n:ℂ) s U ψ η)
    (sp:∀r>R,s r≠0)
    (tip:Tendsto (homogeneousCurrent ψ η) (𝓝[>]R) (𝓝 0))
    (uv:Tendsto (homogeneousCurrent ψ η) atTop (𝓝 q)):
    q=0:=by
  have D(r:ℝ)(hr:R<r):HasDerivAt (homogeneousCurrent ψ η) 0 r:=by
    simpa only [←Complex.ofReal_pow,Complex.ofReal_im,zero_div,zero_mul] using
      scalar_optical_current_jet H hr (sp r hr)
  obtain ⟨k,K⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr=>(D r hr).differentiableAt.differentiableWithinAt) (fun r hr=>(D r hr).deriv)
  have L:Tendsto (homogeneousCurrent ψ η) (𝓝[>]R) (𝓝 k):=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with r hr; exact (K r hr).symm)
  have U:Tendsto (homogeneousCurrent ψ η) atTop (𝓝 k):=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop R] with r hr;exact (K r hr).symm)
  exact (tendsto_nhds_unique uv U).trans (tendsto_nhds_unique L tip)

theorem BF_dirichlet_imaginary_readout_identity (α β:ℂ):
    (β/α).im= -(conj β*α).im/Complex.normSq α:=by
  rw [Complex.div_im,←sub_div]
  congr 1
  simp [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem ActualHomogeneousJostData.actual_Weyl_strict_sign
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈openLaplace) (zi:z.im≠0):
    z.im*(actualDirichletResponse J.α J.β z).im<0:=by
  have pos:0<z.re:=zp
  have hz:z∈closedLaplace:=pos.le
  have rows:=J.real_rows B T hz
  have data:=J.physical_rows B T hz
  have BF:=J.physical_BF B T hz
  obtain ⟨sl,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have opt:=true_nonextremal_optical_clock_atBot T.gravity T.speed T.speedRatio
    (fun r hr=>by simpa only [one_div] using J.background.clock r hr)
  have UV:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 1
  have tip:=homogeneous_growing_tip_current data.2 sl opt pos
  have uv:=homogeneous_strong_BF_UV_current B.mupos UV
    ((eventually_gt_atTop P.R).mono (fun r hr=>(T.speed r hr).ne')) BF
  have zn:(z^2).im≠0:=by
    rw [pow_two,Complex.mul_im,show z.re*z.im+z.im*z.re=2*z.re*z.im by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) pos.ne') zi
  have nonzero:=homogeneous_normalized_nonzero data.2 (Complex.ofReal_ne_zero.mpr T.radius.ne')
  have p:=homogeneous_current_strict_endpoint_sign rows T.speed zn tip uv nonzero
  have αne: J.α z≠0:=((J.response B T).no_nonreal_growth z hz zi).1
  have A:0<Complex.normSq (J.α z):=Complex.normSq_pos.mpr αne
  unfold actualDirichletResponse
  rw [BF_dirichlet_imaginary_readout_identity,←mul_div_assoc]
  apply div_neg_of_neg_of_pos _ A
  have e:(z^2).im=2*z.re*z.im:=by rw [pow_two,Complex.mul_im];ring
  rw [e] at p
  by_contra! bad
  have q:=mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) pos.le) bad
  nlinarith only [p,q]

theorem ActualHomogeneousJostData.actual_Weyl_real_growth_axis
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {n:ℝ} (np:0<n):
    (actualDirichletResponse J.α J.β (n:ℂ)).im=0:=by
  have hz:(n:ℂ)∈closedLaplace:=np.le
  have rows:=J.real_rows B T hz
  have data:=J.physical_rows B T hz
  have BF:=J.physical_BF B T hz
  obtain ⟨sl,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have opt:=true_nonextremal_optical_clock_atBot T.gravity T.speed T.speedRatio
    (fun r hr=>by simpa only [one_div] using J.background.clock r hr)
  have UV:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 1
  have tip:=homogeneous_growing_tip_current data.2 sl opt (show 0<(n:ℂ).re from np)
  have uv:=homogeneous_strong_BF_UV_current B.mupos UV
    ((eventually_gt_atTop P.R).mono (fun r hr=>(T.speed r hr).ne')) BF
  have E:=homogeneous_current_zero_for_real_growth rows (fun r hr=>(T.speed r hr).ne') tip uv
  unfold actualDirichletResponse
  rw [BF_dirichlet_imaginary_readout_identity,E,neg_zero,zero_div]

#print axioms ActualHomogeneousJostData.actual_Weyl_strict_sign
#print axioms ActualHomogeneousJostData.actual_Weyl_real_growth_axis
end AdS4CFT3.Scalar.Thermal.Homogeneous
