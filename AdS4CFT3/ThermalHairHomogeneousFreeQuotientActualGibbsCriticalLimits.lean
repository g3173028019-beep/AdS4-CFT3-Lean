import AdS4CFT3.ThermalHairHomogeneousFreeQuotientActualGibbsCriticalScales

/-! # Critical limits of true physical intensive-coordinate responses

The exact Gibbs coefficient readouts of the actual source-free
branch are now regularized by the appropriate powers of raw
BF amplitude. Their limits follow from the literal affine bald
slices of P and Q, not a fitted critical ansatz:
  H_SS → 2G/(π Vol),
  −G_TT → π Vol B₄/(2G B_can),
  a G_Tj → Vol τ₀/(8G B_can),
  a² (−G_jj/N) → 1/(2 B_can).
The physical heat capacity at fixed source j is T times
−G_TT, hence it tends to Vol B₄/(4G B_can) at T_c=1/(2π).
These are static thermodynamic response coefficients.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

theorem free_quotient_fixed_radius_affine_coeff_limit
    {P:(ℝ×ℝ)→ℝ} {c₀ B D₀:ℝ}
    (D:ContDiffAt ℝ 1 P (0,c₀))
    (base:∀ᶠ c in 𝓝 c₀,P (0,c)=D₀*c+B):
    Tendsto (fun z:ℝ×ℝ=>freeQuotientFixedEntropyCurvatureCoeff P z.1 z.2) (𝓝 (0,c₀)) (𝓝 B):=by
  have cJet:HasDerivAt (fun c:ℝ=>((0:ℝ),c)) ((0:ℝ),1) c₀:=(hasDerivAt_const c₀ 0).prodMk (hasDerivAt_id' c₀)
  have C:=((D.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt c₀ cJet)
  have T:HasDerivAt (fun c:ℝ=>D₀*c+B) D₀ c₀:=by simpa using ((hasDerivAt_id' c₀).const_mul D₀).add_const B
  have dc:=C.unique (T.congr_of_eventuallyEq base)
  let X:=fun z:ℝ×ℝ=>(z.1^2,z.2)
  have X0:X (0,c₀)=(0,c₀):=by simp [X]
  have Xc:ContinuousAt X (0,c₀):=by unfold X;fun_prop
  have pc:ContinuousAt P (X (0,c₀)):=by rw [X0];exact D.continuousAt
  have CP:ContinuousAt (P ∘ X) (0,c₀):=pc.comp Xc
  have jC:ContinuousAt (fderiv ℝ P) (X (0,c₀)):=by rw [X0];exact D.continuousAt_fderiv (by norm_num)
  have JC:=jC.comp Xc
  have aC:ContinuousAt (fun z:ℝ×ℝ=>fderiv ℝ P (X z) (1,0)) (0,c₀):=
    ((ContinuousLinearMap.apply ℝ ℝ ((1:ℝ),0)).continuous.continuousAt).comp JC
  have cC:ContinuousAt (fun z:ℝ×ℝ=>fderiv ℝ P (X z) (0,1)) (0,c₀):=
    ((ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),1)).continuous.continuousAt).comp JC
  have H:ContinuousAt (fun z:ℝ×ℝ=>freeQuotientFixedEntropyCurvatureCoeff P z.1 z.2) (0,c₀):=by
    change ContinuousAt (fun z:ℝ×ℝ=>(P ∘ X) z+z.1^2*fderiv ℝ P (X z) (1,0)-z.2*fderiv ℝ P (X z) (0,1)) _
    fun_prop
  have Z:freeQuotientFixedEntropyCurvatureCoeff P 0 c₀=B:=by
    simp [freeQuotientFixedEntropyCurvatureCoeff,base.self_of_nhds,dc]
    ring
  simpa only [Z] using H.tendsto

theorem free_quotient_critical_response_inputs
    {P Q:(ℝ×ℝ)→ℝ} {c₀ γ B₄ L:ℝ}
    (PD:ContDiffAt ℝ 1 P (0,c₀)) (QD:ContDiffAt ℝ 1 Q (0,c₀))
    (P0:∀ᶠ c in 𝓝 c₀,P (0,c)= -B₄-2*c*L)
    (Q0:∀ᶠ c in 𝓝 c₀,Q (0,c)=2*c+γ*(1+4*L)):
    Tendsto (fun z:ℝ×ℝ=>freeQuotientHorizonRadius z.1 z.2) (𝓝 (0,c₀)) (𝓝 1)∧
      Tendsto (fun z:ℝ×ℝ=>freeQuotientFixedEntropyCurvatureCoeff P z.1 z.2) (𝓝 (0,c₀)) (𝓝 (-B₄))∧
      Tendsto (fun z:ℝ×ℝ=>freeQuotientFixedEntropyCurvatureCoeff Q z.1 z.2) (𝓝 (0,c₀)) (𝓝 (γ*(1+4*L)))∧
      Tendsto (fun z:ℝ×ℝ=>freeQuotientTemperatureRatioMinor P Q z.1 z.2) (𝓝 (0,c₀)) (𝓝 (2*(B₄-γ*(1+4*L)^2/4))):=by
  have R:ContinuousAt (fun z:ℝ×ℝ=>freeQuotientHorizonRadius z.1 z.2) (0,c₀):=by
    unfold freeQuotientHorizonRadius
    fun_prop (disch:=norm_num)
  have R0:freeQuotientHorizonRadius 0 c₀=1:=by simp [freeQuotientHorizonRadius]
  have P0':∀ᶠ c in 𝓝 c₀,P (0,c)=(-2*L)*c-B₄:=by
    filter_upwards [P0] with c e
    rw [e]
    ring
  have p:=free_quotient_fixed_radius_affine_coeff_limit (B:= -B₄) (D₀:= -2*L) PD P0'
  have q:=free_quotient_fixed_radius_thermal_coeff_limit QD Q0
  have C:=free_quotient_minor_continuous_bald PD QD
  have E:=free_quotient_minor_bald_readout (PD.differentiableAt (by norm_num))
    (QD.differentiableAt (by norm_num)) P0 Q0
  have e:freeQuotientTemperatureRatioMinor P Q 0 c₀=2*(B₄-γ*(1+4*L)^2/4):=by rw [E];ring
  exact ⟨by simpa only [R0] using R.tendsto,p,q,by simpa only [e] using C.tendsto⟩

theorem free_quotient_critical_heat_stiffness_limit
    {P Q:(ℝ×ℝ)→ℝ} {c₀ γ vol G B₄ L:ℝ}
    (vp:0<vol) (gp:0<G) (γp:0<γ) (Bp:0<B₄)
    (PD:ContDiffAt ℝ 1 P (0,c₀)) (QD:ContDiffAt ℝ 1 Q (0,c₀))
    (P0:∀ᶠ c in 𝓝 c₀,P (0,c)= -B₄-2*c*L)
    (Q0:∀ᶠ c in 𝓝 c₀,Q (0,c)=2*c+γ*(1+4*L)):
    Tendsto (fun z:ℝ×ℝ=>freeQuotientHeatStiffness (γ*vol/(4*Real.pi*G)) vol G
      (freeQuotientHorizonRadius z.1 z.2) (freeQuotientTemperatureRatioMinor P Q z.1 z.2)
      (freeQuotientFixedEntropyCurvatureCoeff P z.1 z.2) (freeQuotientFixedEntropyCurvatureCoeff Q z.1 z.2))
      (𝓝 (0,c₀)) (𝓝 (2*G/(Real.pi*vol))) :=by
  obtain ⟨r,p,q,Z⟩:=free_quotient_critical_response_inputs PD QD P0 Q0
  let N:=γ*vol/(4*Real.pi*G)
  have Np:0<N:=by dsimp [N];positivity
  have A:0<Real.pi*vol*1^4:=by positivity
  have B:(4*Real.pi^2*(1:ℝ)^3)≠0:=by positivity
  have C:2*N*(-B₄)≠0:=mul_ne_zero (mul_ne_zero (by norm_num) Np.ne') (neg_ne_zero.mpr Bp.ne')
  have d₁: Tendsto (fun z:ℝ×ℝ=>2*G*N*freeQuotientTemperatureRatioMinor P Q z.1 z.2/
      (Real.pi*vol*(freeQuotientHorizonRadius z.1 z.2)^4)) (𝓝 (0,c₀))
      (𝓝 ((2*G*N*(2*(B₄-γ*(1+4*L)^2/4)))/(Real.pi*vol*1^4))) :=
    (Z.const_mul (2*G*N)).div ((r.pow 4).const_mul (Real.pi*vol)) A.ne'
  have d₂: Tendsto (fun z:ℝ×ℝ=>(freeQuotientFixedEntropyCurvatureCoeff Q z.1 z.2)^2/
      (4*Real.pi^2*(freeQuotientHorizonRadius z.1 z.2)^3)) (𝓝 (0,c₀))
      (𝓝 ((γ*(1+4*L))^2/(4*Real.pi^2*1^3))) :=
    (q.pow 2).div ((r.pow 3).const_mul (4*Real.pi^2)) B
  have D:=((d₁.add d₂).neg).div (p.const_mul (2*N)) C
  change Tendsto (fun z:ℝ×ℝ=>freeQuotientHeatStiffness N vol G
      (freeQuotientHorizonRadius z.1 z.2) (freeQuotientTemperatureRatioMinor P Q z.1 z.2)
      (freeQuotientFixedEntropyCurvatureCoeff P z.1 z.2) (freeQuotientFixedEntropyCurvatureCoeff Q z.1 z.2))
      (𝓝 (0,c₀)) (𝓝 (2*G/(Real.pi*vol)))
  rw [←free_quotient_heat_stiffness_bald_value gp vp γp Bp]
  exact D

theorem free_quotient_critical_static_ensemble_response_limits
    {P Q:(ℝ×ℝ)→ℝ} {c₀ γ vol G B₄ L:ℝ}
    (vp:0<vol) (gp:0<G) (γp:0<γ)
    (Bcan:0<B₄-γ*(1+4*L)^2/4)
    (PD:ContDiffAt ℝ 1 P (0,c₀)) (QD:ContDiffAt ℝ 1 Q (0,c₀))
    (P0:∀ᶠ c in 𝓝 c₀,P (0,c)= -B₄-2*c*L)
    (Q0:∀ᶠ c in 𝓝 c₀,Q (0,c)=2*c+γ*(1+4*L)):
    let C:=B₄-γ*(1+4*L)^2/4
    let R:=fun z:ℝ×ℝ=>freeQuotientHorizonRadius z.1 z.2
    let p:=fun z:ℝ×ℝ=>freeQuotientFixedEntropyCurvatureCoeff P z.1 z.2
    let q:=fun z:ℝ×ℝ=>freeQuotientFixedEntropyCurvatureCoeff Q z.1 z.2
    let Z:=fun z:ℝ×ℝ=>freeQuotientTemperatureRatioMinor P Q z.1 z.2
    let H:=fun z:ℝ×ℝ=>freeQuotientHeatStiffness (γ*vol/(4*Real.pi*G)) vol G (R z) (Z z) (p z) (q z)
    Tendsto (fun z=> -(Real.pi*vol*(R z)^4*p z)/(G*Z z)) (𝓝 (0,c₀))
      (𝓝 (Real.pi*vol*B₄/(2*G*C)))∧
    Tendsto (fun z=>vol*(R z)^3*q z/(4*G*Real.sqrt (R z)*Z z)) (𝓝 (0,c₀))
      (𝓝 (vol*γ*(1+4*L)/(8*G*C)))∧
    Tendsto (fun z=>Real.pi*vol*(R z)^4*H z/(2*G*Z z)) (𝓝 (0,c₀))
      (𝓝 (1/(2*C))):=by
  let C:=B₄-γ*(1+4*L)^2/4
  obtain ⟨r,p,q,Z⟩:=free_quotient_critical_response_inputs PD QD P0 Q0
  have Bp:0<B₄:=by
    have n:0≤γ*(1+4*L)^2/4:=by positivity
    linarith
  have H:=free_quotient_critical_heat_stiffness_limit vp gp γp Bp PD QD P0 Q0
  have s:Tendsto (fun z:ℝ×ℝ=>Real.sqrt (freeQuotientHorizonRadius z.1 z.2)) (𝓝 (0,c₀)) (𝓝 1):=by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp r
  have Zn:0<2*C:=by dsimp [C];linarith
  refine ⟨?_,?_,?_⟩
  · have T:=(((r.pow 4).const_mul (Real.pi*vol)).mul p).neg.div (Z.const_mul G) (mul_pos gp Zn).ne'
    convert T using 1 <;> try rfl
    try dsimp [C]
    field_simp [gp.ne',Bcan.ne'] <;> ring
  · have D:4*G*1*(2*C)≠0:=by positivity
    have T:=(((r.pow 3).const_mul vol).mul q).div
      ((s.const_mul (4*G)).mul Z) D
    convert T using 1 <;> try rfl
    apply congrArg nhds
    change vol*γ*(1+4*L)/(8*G*C)=vol*1^3*(γ*(1+4*L))/(4*G*1*(2*C))
    rw [show 4*G*1*(2*C)=8*G*C by ring]
    ring
  · have T:=(((r.pow 4).const_mul (Real.pi*vol)).mul H).div
      (Z.const_mul (2*G)) (mul_pos (mul_pos (by norm_num) gp) Zn).ne'
    convert T using 1 <;> try rfl
    try dsimp [C]
    field_simp [gp.ne',vp.ne',Bcan.ne',Real.pi_ne_zero] <;> ring

#print axioms free_quotient_critical_heat_stiffness_limit
#print axioms free_quotient_critical_static_ensemble_response_limits
end AdS4CFT3.Scalar.Thermal.Homogeneous
