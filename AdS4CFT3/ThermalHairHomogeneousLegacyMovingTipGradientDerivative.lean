import AdS4CFT3.ThermalHairHomogeneousLegacyJointTipFluxLimits
import AdS4CFT3.ThermalHairHomogeneousTipFluxJointDerivative

/-! # Actual near-bald moving horizon scalar second derivative

The individual true physical horizon inputs only require
the vanishing speed and a finite scalar gradient. Near
the reference, the verified original family first jets
give the joint flux slopes f,f'→0, g→2,g'→10. Extend the
two common-zero fluxes continuously at t=0, then use the
joint quotient derivative estimate. The original gradient
φ_r equals their quotient on the exterior, so φ_rr→0
jointly at the moving tip. No family control on φ_rr itself
is postulated.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

def zeroTipFlux (f:ℝ→ℝ) (t:ℝ):ℝ:=if t=0 then 0 else f t

theorem zeroTipFlux_hasDerivAt {f:ℝ→ℝ} {t v:ℝ} (tp:0<t) (J:HasDerivAt f v t):
    HasDerivAt (zeroTipFlux f) v t:=by
  apply J.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds tp] with s hs
  change 0<s at hs
  simp [zeroTipFlux,hs.ne']

theorem zeroTipFlux_continuousOn {f:ℝ→ℝ} {a:ℝ}
    (F:Tendsto f (𝓝[>](0:ℝ)) (𝓝 0)) (C:∀t>0,ContinuousAt f t):
    ContinuousOn (zeroTipFlux f) (Icc 0 a):=by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with e | tp
  · subst t
    rw [←continuousWithinAt_sdiff_self]
    change Tendsto (zeroTipFlux f) (𝓝[Icc (0:ℝ) a \ {0}] 0) (𝓝 (zeroTipFlux f 0))
    have U:Tendsto (zeroTipFlux f) (𝓝[>](0:ℝ)) (𝓝 0):=by
      apply F.congr'
      filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>](0:ℝ))] with t ht
      change 0<t at ht
      simp [zeroTipFlux,ht.ne']
    simpa [zeroTipFlux] using U.mono_left (nhdsWithin_mono _ (show Icc (0:ℝ) a \ {0}⊆Ioi 0 from
      fun t ht=>lt_of_le_of_ne ht.1.1 (by simpa [eq_comm] using ht.2)))
  · apply ContinuousAt.continuousWithinAt
    apply (C t tp).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds tp] with r hr
    change 0<r at hr
    simp [zeroTipFlux,hr.ne']

theorem tip_distance_radial_tendsto (R:ℝ):
    Tendsto (fun t:ℝ=>R+t) (𝓝[>](0:ℝ)) (𝓝[>]R):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun t:ℝ=>t) (𝓝[>](0:ℝ)) (𝓝 0)).const_add R)
  · filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>](0:ℝ))] with t ht
    change 0<t at ht
    change R<R+t
    linarith

structure OriginalIndividualTipFluxEnd (R γ h s:ℝ) (m χ φ:QBFArealChart→ℝ):Prop where
  speedZero : Tendsto (legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s)) (𝓝[>]R) (𝓝 0)
  gradientFinite : ∃p0:ℝ,Tendsto (deriv (qBFFamilySlice φ s)) (𝓝[>]R) (𝓝 p0)
  speedPositive : ∀r>R,0<legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s) r

theorem original_individual_tip_flux_end_from_physical
    {R γ lam μ s h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (E:LegacyQuarticPhysicalEnds R γ lam μ s h m χ φ):
    OriginalIndividualTipFluxEnd R γ h s m χ φ:=by
  let P:=legacyQuarticProblem R γ lam μ s h m χ φ
  have T:=E.horizon.speedRatio
  have rt:Tendsto (fun r:ℝ=>r-R) (𝓝[>]R) (𝓝 0):=by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun r:ℝ=>r) (𝓝[>]R) (𝓝 R)).sub_const R
  have s0:Tendsto P.s (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>P.s r/(r-R)*(r-R)) (𝓝[>]R) (𝓝 0) by simpa using T.mul rt).congr'
    filter_upwards [(self_mem_nhdsWithin : Ioi R∈𝓝[>]R)] with r hr
    change R<r at hr
    field_simp [(sub_pos.mpr hr).ne']
  exact ⟨s0,⟨E.p₀,E.horizon.scalarTip⟩,E.horizon.speed⟩

def movingTipNumerator (R:ℝ→ℝ) (γ:ℝ) (m χ φ:QBFArealChart→ℝ) (s:ℝ):ℝ→ℝ:=
  zeroTipFlux (fun t=>tipFluxNumerator γ (qBFMetricLapse χ s) (qBFMetricBlack m s) (qBFFamilySlice φ s) (R s+t))

def movingTipDenominator (R:ℝ→ℝ) (m χ:QBFArealChart→ℝ) (s:ℝ):ℝ→ℝ:=
  zeroTipFlux (fun t=>tipFluxDenominator (qBFMetricLapse χ s) (qBFMetricBlack m s) (R s+t))

theorem original_quartic_moving_flux_derivative_joint_zero
    {R δ:ℝ→ℝ} {b γ h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (Ends:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ):
    Tendsto (fun w:ℝ×ℝ=>deriv (deriv (qBFFamilySlice φ w.1)) (R w.1+w.2))
      (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 0):=by
  let A:=movingTipNumerator R γ m χ φ
  let B:=movingTipDenominator R m χ
  let f:=movingTipFluxF R h χ φ
  let g:=movingTipFluxG R γ h m χ φ
  let df:=movingTipFluxFPrime R γ h χ φ
  let dg:=movingTipFluxGPrime R γ h m χ φ
  have J:=original_quartic_actual_joint_tip_flux_limits gp Rc Rb D E
  have C:∀ᶠ s in 𝓝 b,ContinuousOn (A s) (Icc 0 1)∧ContinuousOn (B s) (Icc 0 1)∧
      A s 0=0∧B s 0=0∧(∀t∈Ioo (0:ℝ) 1,HasDerivAt (A s) (f s t) t)∧
      (∀t∈Ioo (0:ℝ) 1,HasDerivAt (B s) (g s t) t)∧(∀t∈Ioo (0:ℝ) 1,HasDerivAt (f s) (df s t) t)∧
      (∀t∈Ioo (0:ℝ) 1,HasDerivAt (g s) (dg s t) t):=by
    filter_upwards [E,Ends] with s E0 End
    have aJ(t:ℝ)(tp:0<t):HasDerivAt (A s) (f s t) t:=by
      have H: R s<R s+t:=by linarith
      have K:=(original_quartic_tip_flux_radial_jets E0.onShell H).1
      apply zeroTipFlux_hasDerivAt tp
      simpa only [f,movingTipFluxF,one_mul,mul_one,Function.comp_def,qBFFamilySlice] using K.comp t ((hasDerivAt_id' t).const_add (R s))
    have bJ(t:ℝ)(tp:0<t):HasDerivAt (B s) (g s t) t:=by
      have H: R s<R s+t:=by linarith
      have K:=(original_quartic_tip_flux_radial_jets E0.onShell H).2.1
      apply zeroTipFlux_hasDerivAt tp
      simpa only [g,movingTipFluxG,one_mul,mul_one,Function.comp_def,qBFFamilySlice] using K.comp t ((hasDerivAt_id' t).const_add (R s))
    have s0:=End.speedZero.comp (tip_distance_radial_tendsto (R s))
    obtain ⟨p0,Pl⟩:=End.gradientFinite
    have p0:=Pl.comp (tip_distance_radial_tendsto (R s))
    have rt:Tendsto (fun t:ℝ=>R s+t) (𝓝[>](0:ℝ)) (𝓝 (R s)):=by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds:Tendsto (fun t:ℝ=>t) (𝓝[>](0:ℝ)) (𝓝 0)).const_add (R s))
    have Bl:Tendsto (fun t=>tipFluxDenominator (qBFMetricLapse χ s) (qBFMetricBlack m s) (R s+t)) (𝓝[>](0:ℝ)) (𝓝 0):=by
      simpa [tipFluxDenominator,Function.comp_def] using (rt.pow 2).mul s0
    have Al:Tendsto (fun t=>tipFluxNumerator γ (qBFMetricLapse χ s) (qBFMetricBlack m s) (qBFFamilySlice φ s) (R s+t)) (𝓝[>](0:ℝ)) (𝓝 0):=by
      simpa [tipFluxNumerator,tipFluxDenominator,Function.comp_def] using Bl.mul p0
    have ac:ContinuousOn (A s) (Icc 0 1):=by
      apply zeroTipFlux_continuousOn Al
      intro t tp
      have H:R s<R s+t:=by linarith
      exact (((original_quartic_tip_flux_radial_jets E0.onShell H).1).comp t ((hasDerivAt_id' t).const_add (R s))).continuousAt
    have bc:ContinuousOn (B s) (Icc 0 1):=by
      apply zeroTipFlux_continuousOn Bl
      intro t tp
      have H:R s<R s+t:=by linarith
      exact (((original_quartic_tip_flux_radial_jets E0.onShell H).2.1).comp t ((hasDerivAt_id' t).const_add (R s))).continuousAt
    refine ⟨ac,bc,by simp [A,movingTipNumerator,zeroTipFlux],by simp [B,movingTipDenominator,zeroTipFlux],
      fun t ht=>aJ t ht.1,fun t ht=>bJ t ht.1,?_,?_⟩
    · intro t ht
      have H:R s<R s+t:=by linarith [ht.1]
      have K:=(original_quartic_tip_flux_radial_jets E0.onShell H).2.2.1
      unfold f df movingTipFluxF movingTipFluxFPrime
      simpa only [one_mul,mul_one,Function.comp_def,qBFFamilySlice] using K.comp t ((hasDerivAt_id' t).const_add (R s))
    · intro t ht
      have H:R s<R s+t:=by linarith [ht.1]
      have K:=(original_quartic_tip_flux_radial_jets E0.onShell H).2.2.2
      unfold g dg movingTipFluxG movingTipFluxGPrime
      simpa only [one_mul,mul_one,Function.comp_def,qBFFamilySlice] using K.comp t ((hasDerivAt_id' t).const_add (R s))
  have Q:=joint_near_tip_flux_quotient_derivative (a:=1) zero_lt_one (by norm_num:0<(2:ℝ)) C J.f J.fPrime J.g J.gPrime
  apply Q.congr'
  let L:Filter (ℝ×ℝ):=𝓝 b ×ˢ 𝓝[>](0:ℝ)
  have fr:Tendsto (Prod.fst:ℝ×ℝ→ℝ) L (𝓝 b):=tendsto_fst
  have tp:∀ᶠ w:ℝ×ℝ in L,0<w.2:=tendsto_snd.eventually (self_mem_nhdsWithin:Ioi (0:ℝ)∈𝓝[>](0:ℝ))
  filter_upwards [fr.eventually E,fr.eventually Ends,tp] with w E0 End wt
  have eq:(fun t=>A w.1 t/B w.1 t)=ᶠ[𝓝 w.2] (fun t=>deriv (qBFFamilySlice φ w.1) (R w.1+t)):=by
    filter_upwards [Ioi_mem_nhds wt] with t ht
    change 0<t at ht
    have H:R w.1<R w.1+t:=by linarith
    have RP:=E0.onShell.radius.trans H
    have SP:=End.speedPositive (R w.1+t) H
    simp only [A,B,movingTipNumerator,movingTipDenominator,zeroTipFlux,if_neg ht.ne',tipFluxNumerator,tipFluxDenominator]
    field_simp [RP.ne',SP.ne']
  rw [eq.deriv_eq]
  have T:R w.1<R w.1+w.2:=by linarith
  have D0:=((E0.onShell.background.scalar₂ _ T).hasDerivAt).comp w.2 ((hasDerivAt_id' w.2).const_add (R w.1))
  simpa only [Function.comp_def,mul_one] using D0.deriv

#print axioms original_quartic_moving_flux_derivative_joint_zero
end AdS4CFT3.Scalar.Thermal.Homogeneous

