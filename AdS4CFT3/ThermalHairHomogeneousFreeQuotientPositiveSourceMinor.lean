import AdS4CFT3.ThermalHairHomogeneousFreeQuotientFixedEntropyCubic

/-! # Positive raw source minor from the physical quartic overlap

For the measured Hawking gravity K=2+a²Q and physical BF
ratio χ=χ₀+log(1−a²c)/2+a²P the exact source determinant
at χ=κ is −2a⁴α/a/(4π) times this minor. In the bald limit
P(0,c)=−B₄−2cL, Q(0,c)=2c+τ₀, it is
2(B₄−τ₀(L+1/4)), independently of the limiting shape c.
The positive canonical quartic coefficient gives its sign
on the genuine near-bald nonzero-amplitude branch.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set
open scoped Topology

def freeQuotientTemperatureRatioMinor (P Q:(ℝ×ℝ)→ℝ) (a c:ℝ):ℝ:=
  (Q (a^2,c)+a^2*fderiv ℝ Q (a^2,c) (1,0))*
    (fderiv ℝ P (a^2,c) (0,1)-1/(2*(1-a^2*c)))-
  fderiv ℝ Q (a^2,c) (0,1)*(P (a^2,c)+a^2*fderiv ℝ P (a^2,c) (1,0)-c/(2*(1-a^2*c)))

theorem free_quotient_minor_continuous_bald
    {P Q:(ℝ×ℝ)→ℝ} {c₀:ℝ}
    (PD:ContDiffAt ℝ 1 P (0,c₀)) (QD:ContDiffAt ℝ 1 Q (0,c₀)):
    ContinuousAt (fun z:ℝ×ℝ=>freeQuotientTemperatureRatioMinor P Q z.1 z.2) (0,c₀):=by
  let X:=fun z:ℝ×ℝ=>(z.1^2,z.2)
  have X0:X (0,c₀)=(0,c₀):=by simp [X]
  have Xc:ContinuousAt X (0,c₀):=by unfold X;fun_prop
  have pc:ContinuousAt P (X (0,c₀)):=by rw [X0];exact PD.continuousAt
  have qc:ContinuousAt Q (X (0,c₀)):=by rw [X0];exact QD.continuousAt
  have CP:ContinuousAt (P ∘ X) (0,c₀):=pc.comp Xc
  have CQ:ContinuousAt (Q ∘ X) (0,c₀):=qc.comp Xc
  have pC:ContinuousAt (fderiv ℝ P) (X (0,c₀)):=by rw [X0];exact PD.continuousAt_fderiv (by norm_num)
  have qC:ContinuousAt (fderiv ℝ Q) (X (0,c₀)):=by rw [X0];exact QD.continuousAt_fderiv (by norm_num)
  have PJC:=pC.comp Xc
  have QJC:=qC.comp Xc
  have Pa:ContinuousAt (fun z:ℝ×ℝ=>fderiv ℝ P (X z) (1,0)) (0,c₀):=
    ((ContinuousLinearMap.apply ℝ ℝ ((1:ℝ),0)).continuous.continuousAt).comp PJC
  have Pc:ContinuousAt (fun z:ℝ×ℝ=>fderiv ℝ P (X z) (0,1)) (0,c₀):=
    ((ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),1)).continuous.continuousAt).comp PJC
  have Qa:ContinuousAt (fun z:ℝ×ℝ=>fderiv ℝ Q (X z) (1,0)) (0,c₀):=
    ((ContinuousLinearMap.apply ℝ ℝ ((1:ℝ),0)).continuous.continuousAt).comp QJC
  have Qc:ContinuousAt (fun z:ℝ×ℝ=>fderiv ℝ Q (X z) (0,1)) (0,c₀):=
    ((ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),1)).continuous.continuousAt).comp QJC
  change ContinuousAt (fun z:ℝ×ℝ=>
    ((Q ∘ X) z+z.1^2*fderiv ℝ Q (X z) (1,0))*
      (fderiv ℝ P (X z) (0,1)-1/(2*(1-z.1^2*z.2)))-
    fderiv ℝ Q (X z) (0,1)*((P ∘ X) z+z.1^2*fderiv ℝ P (X z) (1,0)-z.2/(2*(1-z.1^2*z.2)))) _
  fun_prop (disch:=norm_num)

theorem free_quotient_minor_bald_readout
    {P Q:(ℝ×ℝ)→ℝ} {c₀ B₄ L τ₀:ℝ} (PD:DifferentiableAt ℝ P (0,c₀))
    (QD:DifferentiableAt ℝ Q (0,c₀))
    (P0:∀ᶠ c in 𝓝 c₀,P (0,c)= -B₄-2*c*L)
    (Q0:∀ᶠ c in 𝓝 c₀,Q (0,c)=2*c+τ₀):
    freeQuotientTemperatureRatioMinor P Q 0 c₀=2*(B₄-τ₀*(L+1/4)):=by
  have cJet:HasDerivAt (fun c:ℝ=>((0:ℝ),c)) ((0:ℝ),1) c₀:=(hasDerivAt_const c₀ 0).prodMk (hasDerivAt_id' c₀)
  have p:=PD.hasFDerivAt.comp_hasDerivAt c₀ cJet
  have q:=QD.hasFDerivAt.comp_hasDerivAt c₀ cJet
  have dp:HasDerivAt (fun c:ℝ=> -B₄-2*c*L) (-2*L) c₀:=by
    apply ((hasDerivAt_const c₀ (-B₄)).fun_sub (((hasDerivAt_id' c₀).const_mul 2).mul_const L)).congr_deriv
    ring
  have dq:HasDerivAt (fun c:ℝ=>2*c+τ₀) 2 c₀:=by
    simpa using ((hasDerivAt_id' c₀).const_mul 2).add_const τ₀
  have pc:=p.unique (dp.congr_of_eventuallyEq P0)
  have qc:=q.unique (dq.congr_of_eventuallyEq Q0)
  simp [freeQuotientTemperatureRatioMinor,pc,qc,P0.self_of_nhds,Q0.self_of_nhds]
  ring

theorem free_quotient_minor_positive_near_bald
    {P Q:(ℝ×ℝ)→ℝ} {c₀ B₄ L τ₀:ℝ} (Bcan:τ₀*(L+1/4)<B₄)
    (PD:ContDiffAt ℝ 1 P (0,c₀)) (QD:ContDiffAt ℝ 1 Q (0,c₀))
    (P0:∀ᶠ c in 𝓝 c₀,P (0,c)= -B₄-2*c*L)
    (Q0:∀ᶠ c in 𝓝 c₀,Q (0,c)=2*c+τ₀):
    ∀ᶠ z in 𝓝 ((0:ℝ),c₀),0<freeQuotientTemperatureRatioMinor P Q z.1 z.2:=by
  have e:=free_quotient_minor_bald_readout (PD.differentiableAt (by norm_num))
    (QD.differentiableAt (by norm_num)) P0 Q0
  exact (free_quotient_minor_continuous_bald PD QD).tendsto.eventually
    (Ioi_mem_nhds (show 0<freeQuotientTemperatureRatioMinor P Q 0 c₀ by rw [e];linarith))

theorem actual_canonical_quartic_positive_minor
    {P Q:(ℝ×ℝ)→ℝ} {c₀ B₄ L γ:ℝ}
    (Bcan:0<B₄-γ*(1+4*L)^2/4)
    (PD:ContDiffAt ℝ 1 P (0,c₀)) (QD:ContDiffAt ℝ 1 Q (0,c₀))
    (P0:∀ᶠ c in 𝓝 c₀,P (0,c)= -B₄-2*c*L)
    (Q0:∀ᶠ c in 𝓝 c₀,Q (0,c)=2*c+γ*(1+4*L)):
    ∀ᶠ z in 𝓝 ((0:ℝ),c₀),0<freeQuotientTemperatureRatioMinor P Q z.1 z.2:=by
  apply free_quotient_minor_positive_near_bald (τ₀:=γ*(1+4*L)) _ PD QD P0 Q0
  nlinarith only [Bcan]

#print axioms actual_canonical_quartic_positive_minor
end AdS4CFT3.Scalar.Thermal.Homogeneous
