import AdS4CFT3.ThermalHairPolarDynamicNormalizedIncomingBasis

/-!
# The true common-optical-phase advanced normalization is globally unique

Two incoming solutions with the same true optical phase
and the same regular normalized advanced size/matter
data at the nonextremal horizon agree as actual original
fields on the whole exterior. This follows from the
already checked physical canonical incoming span:
its two coefficients are recovered exactly by dividing
by the common nonzero phase and taking the ordinary
advanced tip limits. It gives normalization uniqueness
across different local analytic seed apertures without
constructing another fundamental system.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem NormalizedAdvancedPair.actual_coefficients_from_shared_phase
    {P:PhysicalWeylProblem} (B:WeylBackground P) {z:ℂ} (zn:z≠0)
    (H:NormalizedAdvancedPair P z)
    {m α β c v:ℂ} {w:ℝ→Cell} (W:IncomingPacket P z m α β w)
    {adv:ℝ→Advanced}
    (rel:∀ᶠ r:ℝ in 𝓝[>]P.R,w r=stationary r (P.s r) z (H.phase r) (adv r))
    (size:Tendsto (fun r=>(adv r).size) (𝓝[>]P.R) (𝓝 c))
    (matter:Tendsto (fun r=>(adv r).matter) (𝓝[>]P.R) (𝓝 v)):
    ∀r>P.R,w r=waveCombine c v (H.w 0) (H.w 1) r:=by
  obtain ⟨x,y,E⟩:=(H.physicalBasis B zn).spans_original B zn W
  have sizeEq:∀ᶠ r:ℝ in 𝓝[>]P.R,
      (adv r).size=x*(H.adv 0 r).size+y*(H.adv 1 r).size:=by
    filter_upwards [H.phaseNonzero,H.related 0,H.related 1,rel,self_mem_nhdsWithin] with r hn e₁ e₂ relw rr
    have A:=congrArg (fun u:Cell=>u 2) (E r rr)
    change w r 2=x*(H.w 0 r 2)+y*(H.w 1 r 2) at A
    rw [relw,e₁,e₂] at A
    change H.phase r*(adv r).size=x*(H.phase r*(H.adv 0 r).size)+y*(H.phase r*(H.adv 1 r).size) at A
    have e:H.phase r*((adv r).size-(x*(H.adv 0 r).size+y*(H.adv 1 r).size))=0:=by
      linear_combination A
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hn)
  have matterEq:∀ᶠ r:ℝ in 𝓝[>]P.R,
      (adv r).matter=x*(H.adv 0 r).matter+y*(H.adv 1 r).matter:=by
    filter_upwards [H.phaseNonzero,H.related 0,H.related 1,rel,self_mem_nhdsWithin] with r hn e₁ e₂ relw rr
    have A:=congrArg (fun u:Cell=>u 3) (E r rr)
    change w r 3=x*(H.w 0 r 3)+y*(H.w 1 r 3) at A
    rw [relw,e₁,e₂] at A
    change H.phase r*(adv r).matter=x*(H.phase r*(H.adv 0 r).matter)+y*(H.phase r*(H.adv 1 r).matter) at A
    have e:H.phase r*((adv r).matter-(x*(H.adv 0 r).matter+y*(H.adv 1 r).matter))=0:=by
      linear_combination A
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hn)
  have sx:Tendsto (fun r=>x*(H.adv 0 r).size+y*(H.adv 1 r).size) (𝓝[>]P.R) (𝓝 x):=by
    simpa only [mul_one,mul_zero,add_zero] using (H.firstSize.const_mul x).add (H.secondSize.const_mul y)
  have my:Tendsto (fun r=>x*(H.adv 0 r).matter+y*(H.adv 1 r).matter) (𝓝[>]P.R) (𝓝 y):=by
    simpa only [mul_one,mul_zero,zero_add] using (H.firstMatter.const_mul x).add (H.secondMatter.const_mul y)
  have cx:c=x:=tendsto_nhds_unique (size.congr' sizeEq) sx
  have vy:v=y:=tendsto_nhds_unique (matter.congr' matterEq) my
  rw [cx,vy]
  exact E

theorem normalized_advanced_pair_unique_common_phase {P:PhysicalWeylProblem}
    (B:WeylBackground P) {z:ℂ} (zn:z≠0) (H K:NormalizedAdvancedPair P z)
    (phase:H.phase=K.phase):
    ∀i,∀r>P.R,H.w i r=K.w i r:=by
  have rel(i:Fin 2):∀ᶠ r:ℝ in 𝓝[>]P.R,K.w i r=stationary r (P.s r) z (H.phase r) (K.adv i r):=by
    rw [phase]
    exact K.related i
  intro i r hr
  fin_cases i
  · change H.w 0 r=K.w 0 r
    have eq:=H.actual_coefficients_from_shared_phase B zn (K.packet 0) (rel 0) K.firstSize K.firstMatter r hr
    rw [eq];funext j;simp [waveCombine,cellCombine]
  · change H.w 1 r=K.w 1 r
    have eq:=H.actual_coefficients_from_shared_phase B zn (K.packet 1) (rel 1) K.secondSize K.secondMatter r hr
    rw [eq];funext j;simp [waveCombine,cellCombine]

theorem actual_incoming_packet_readouts_unique {P:PhysicalWeylProblem}
    (B:WeylBackground P) {z m α β m' α' β':ℂ} {w v:ℝ→Cell}
    (W:IncomingPacket P z m α β w) (V:IncomingPacket P z m' α' β' v)
    (E:∀r>P.R,w r=v r):
    m=m'∧α=α'∧β=β':=by
  have ev:∀ᶠ r:ℝ in atTop,w r=v r:=(eventually_gt_atTop P.R).mono E
  obtain ⟨_,_,WM⟩:=W.metric
  obtain ⟨_,_,VM⟩:=V.metric
  have m0:m=m':=tendsto_nhds_unique (WM.angular.congr' (ev.mono (fun r h=>congrArg (fun x:Cell=>x 2) h))) VM.angular
  have scale:=(actual_BF_boundary_weight B.mupos).toScale
  have S:=W.BF.scaled scale
  have T:=V.BF.scaled scale
  have fit:∀ᶠ r:ℝ in atTop,
      fieldX dynBFWeight w r/(dynBFLog P.mu r)=fieldX dynBFWeight v r/(dynBFLog P.mu r):=by
    filter_upwards [ev] with r e
    unfold fieldX
    rw [e]
  have a0:α=α':=tendsto_nhds_unique (S.congr' fit) T
  have fit':∀ᶠ r:ℝ in atTop,dynBFWeight r*w r 3-dynBFLog P.mu r*α=
    dynBFWeight r*v r 3-dynBFLog P.mu r*α':=by
    filter_upwards [ev] with r e
    rw [e,a0]
  exact ⟨m0,a0,tendsto_nhds_unique (W.BF.response.congr' fit') V.BF.response⟩

theorem normalized_advanced_pair_source_unique_common_phase {P:PhysicalWeylProblem}
    (B:WeylBackground P) {z:ℂ} (zn:z≠0) (H K:NormalizedAdvancedPair P z)
    (phase:H.phase=K.phase):
    ∀i,H.m i=K.m i∧H.α i=K.α i∧H.β i=K.β i:=fun i=>
  actual_incoming_packet_readouts_unique B (H.packet i) (K.packet i)
    (normalized_advanced_pair_unique_common_phase B zn H K phase i)

#print axioms normalized_advanced_pair_source_unique_common_phase
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
