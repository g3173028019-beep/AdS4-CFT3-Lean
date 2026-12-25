import AdS4CFT3.ThermalHairHomogeneousRawAmplitudeRadiusStateChart

/-! # Nondegenerate actual extensive state chart of a free-radius hairy branch

Compose the exact raw amplitude-radius chart with the actual
physical area entropy and BF α readouts. Its smooth local
inverse exists for every nonzero amplitude on the positive
radius region. If the genuine nonlinear physical horizon chart
is locally invertible and reproduces these actual nearby
extensive observables, the true static state Jacobian must
be nonsingular. In particular α_a≠0 follows, rather than
being independently required, for these realized free-radius
hairy families (with the actual source-state derivative).
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def freeQuotientExtensiveStateChart (vol G:ℝ):(ℝ×ℝ)→(ℝ×ℝ):=
  rawAmplitudeRadiusStateChart vol G ∘ freeQuotientAmplitudeRadiusChart

def freeQuotientExtensiveStateInverse (vol G:ℝ):(ℝ×ℝ)→(ℝ×ℝ):=
  freeQuotientInverseAmplitudeChart ∘ rawAmplitudeRadiusStateInverse vol G

theorem free_quotient_inverse_amplitude_C1 {a R:ℝ} (an:a≠0) (rn:R≠0):
    ContDiffAt ℝ 1 freeQuotientInverseAmplitudeChart (a,R):=by
  have A:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>x.1) (a,R):=contDiffAt_fst
  have R0:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>x.2) (a,R):=contDiffAt_snd
  have den:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>x.1^2) (a,R):=A.pow 2
  have num:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>1-x.2⁻¹^2) (a,R):=
    contDiffAt_const.sub ((R0.inv rn).pow 2)
  exact A.prodMk (num.div den (pow_ne_zero 2 an))

theorem free_quotient_true_extensive_state_local_inverse
    {vol G a c:ℝ} (vp:0<vol) (gp:0<G) (an:a≠0) (p:0<1-a^2*c):
    let E:=freeQuotientExtensiveStateChart vol G
    let g:=freeQuotientExtensiveStateInverse vol G
    g (E (a,c))=(a,c)∧ContDiffAt ℝ 1 g (E (a,c))∧
      (∀ᶠ z in 𝓝 (a,c),g (E z)=z)∧(∀ᶠ y in 𝓝 (E (a,c)),E (g y)=y):=by
  let A:=freeQuotientAmplitudeRadiusChart
  let I:=freeQuotientInverseAmplitudeChart
  let E:=rawAmplitudeRadiusStateChart vol G
  let g:=rawAmplitudeRadiusStateInverse vol G
  have rp:0<(A (a,c)).2:=free_quotient_radius_pos p
  obtain ⟨ga,gc,left,right⟩:=actual_raw_amplitude_radius_state_local_inverse vp gp rp
  change g (E (A (a,c)))=A (a,c) at ga
  change ContDiffAt ℝ 1 g (E (A (a,c))) at gc
  have inva:I (A (a,c))=(a,c):=free_quotient_chart_inverse_left an p
  have IA:ContDiffAt ℝ 1 I (A (a,c)):=free_quotient_inverse_amplitude_C1 an rp.ne'
  have IG:ContDiffAt ℝ 1 I (g (E (A (a,c)))):=by rwa [ga]
  have G:ContDiffAt ℝ 1 (I ∘ g) (E (A (a,c))):=IG.comp _ gc
  have ac:ContinuousAt A (a,c):=(free_quotient_amplitude_radius_chart_fderiv p).continuousAt
  have ane:∀ᶠ z in 𝓝 (a,c),z.1≠0:=
    continuous_fst.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds an)
  have pos:∀ᶠ z in 𝓝 (a,c),0<1-z.1^2*z.2:=by
    have q:ContinuousAt (fun z:ℝ×ℝ=>1-z.1^2*z.2) (a,c):=by fun_prop
    exact q.tendsto.eventually (Ioi_mem_nhds p)
  refine ⟨?_,G,?_,?_⟩
  · change I (g (E (A (a,c))))=(a,c)
    rw [ga,inva]
  · filter_upwards [ane,pos,ac.tendsto.eventually left] with z zn zp e
    change I (g (E (A z)))=z
    change g (E (A z))=A z at e
    rw [e]
    rcases z with ⟨a',c'⟩
    exact free_quotient_chart_inverse_left zn zp
  · have gt:=gc.continuousAt.tendsto
    rw [ga] at gt
    have Hne:∀ᶠ z in 𝓝 (A (a,c)),z.1≠0:=
      continuous_fst.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds an)
    have Hpos:∀ᶠ z in 𝓝 (A (a,c)),0<z.2:=
      continuous_snd.continuousAt.tendsto.eventually (Ioi_mem_nhds rp)
    filter_upwards [right,gt.eventually Hne,gt.eventually Hpos] with y e yn yp
    change E (A (I (g y)))=y
    have E0:A (I (g y))=g y:=free_quotient_chart_inverse_right yn yp
    rw [E0]
    exact e

theorem actual_horizon_state_inverse_from_raw_quotient
    {vol G a c:ℝ} (vp:0<vol) (gp:0<G) (an:a≠0) (p:0<1-a^2*c)
    {H S h:(ℝ×ℝ)→(ℝ×ℝ)}
    (HC:ContDiffAt ℝ 1 H (a,c)) (h0:h (H (a,c))=(a,c))
    (hC:ContinuousAt h (H (a,c)))
    (hr:∀ᶠ y in 𝓝 (H (a,c)),H (h y)=y)
    (read:∀ᶠ z in 𝓝 (a,c),S (H z)=freeQuotientExtensiveStateChart vol G z):
    ∃g:(ℝ×ℝ)→(ℝ×ℝ),ContDiffAt ℝ 1 g (S (H (a,c)))∧
      (∀ᶠ y in 𝓝 (H (a,c)),g (S y)=y):=by
  let E:=freeQuotientExtensiveStateChart vol G
  let k:=freeQuotientExtensiveStateInverse vol G
  have read0:S (H (a,c))=E (a,c):=read.self_of_nhds
  obtain ⟨k0,kC,kl,kr⟩:=free_quotient_true_extensive_state_local_inverse vp gp an p
  change k (E (a,c))=(a,c) at k0
  have H0:ContDiffAt ℝ 1 H (k (E (a,c))):=by rwa [k0]
  have gC:ContDiffAt ℝ 1 (H ∘ k) (E (a,c)):=H0.comp _ kC
  have ht:=hC.tendsto
  rw [h0] at ht
  refine ⟨H ∘ k,by rwa [read0],?_⟩
  filter_upwards [hr,ht.eventually read,ht.eventually kl] with y e f q
  change H (k (S y))=y
  rw [e] at f
  change S y=E (h y) at f
  change k (E (h y))=h y at q
  rw [f,q,e]

theorem actual_raw_quotient_horizon_state_response_alpha_nonzero
    {vol G a c:ℝ} (vp:0<vol) (gp:0<G) (an:a≠0) (p:0<1-a^2*c)
    {H S h:(ℝ×ℝ)→(ℝ×ℝ)}
    (HC:ContDiffAt ℝ 1 H (a,c)) (h0:h (H (a,c))=(a,c))
    (hC:ContinuousAt h (H (a,c)))
    (hr:∀ᶠ y in 𝓝 (H (a,c)),H (h y)=y)
    (read:∀ᶠ z in 𝓝 (a,c),S (H z)=freeQuotientExtensiveStateChart vol G z)
    (M:RealStaticStateResponse) {q u:ℝ}
    (SD:HasFDerivAt S (M.horizonStateJacobian q u) (H (a,c))):
    M.αa≠0:=by
  obtain ⟨g,gc,l⟩:=actual_horizon_state_inverse_from_raw_quotient vp gp an p HC h0 hC hr read
  exact actual_horizon_state_left_inverse_requires_nonzero_scalar_response M SD (gc.differentiableAt (by norm_num)) l

#print axioms free_quotient_true_extensive_state_local_inverse
#print axioms actual_raw_quotient_horizon_state_response_alpha_nonzero
end AdS4CFT3.Scalar.Thermal.Homogeneous
