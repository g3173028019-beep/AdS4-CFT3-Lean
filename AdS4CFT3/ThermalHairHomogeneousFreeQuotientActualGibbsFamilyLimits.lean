import AdS4CFT3.ThermalHairHomogeneousFreeQuotientActualGibbsCriticalLimits
import AdS4CFT3.ThermalHairHomogeneousFreeQuotientActualChartCriticalResponse

/-! # Actual source-free branch's critical thermodynamic response limits

For any realized family approaching the bald critical controls,
whose physical canonical response is obtained from the genuine
nearby nonlinear physical chart, apply the exact chart identities
pointwise and the verified continuous coefficient limits. Thus
the actual physical thermodynamic responses (not merely the
auxiliary coefficient functions) have the critical limits:
finite heat stiffness, finite fixed-source heat derivative,
1/a mixed thermal response and 1/a² isothermal scalar response.
The source-free approach, genuine chart readouts and canonical
reciprocity are explicitly retained; no all-mode statement.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

theorem actual_free_quotient_source_free_family_critical_gibbs_responses
    {ι:Type*} {l:Filter ι} {z:ι→ℝ×ℝ} {M:ι→RealStaticStateResponse}
    {vol G γ c₀ χ₀ κ B₄ L:ℝ}
    (vp:0<vol) (gp:0<G) (γp:0<γ) (Bcan:0<B₄-γ*(1+4*L)^2/4)
    {P Q H:(ℝ×ℝ)→ℝ}
    (PD:ContDiffAt ℝ 1 P (0,c₀)) (QD:ContDiffAt ℝ 1 Q (0,c₀))
    (HC:ContDiffAt ℝ 1 H (0,c₀))
    (Pslice:∀ᶠ c in 𝓝 c₀,P (0,c)= -B₄-2*c*L)
    (Qslice:∀ᶠ c in 𝓝 c₀,Q (0,c)=2*c+γ*(1+4*L))
    (bald:Tendsto z l (𝓝 (0,c₀)))
    (obs:let Φ:=freeQuotientPhysicalHorizonChart H
      let N:=γ*vol/(4*Real.pi*G)
      ∀ᶠ s in l,(z s).1≠0∧0<1-(z s).1^2*(z s).2∧
        κ=freeQuotientMeasuredRatio P χ₀ (z s)∧
        ∃(F S:(ℝ×ℝ)→(ℝ×ℝ)) (E:(ℝ×ℝ)→ℝ),
        ∃O:GenuineHorizonChartObservation N F S E (Φ (z s)),
        M s=O.response∧
        DifferentiableAt ℝ F (Φ (z s))∧DifferentiableAt ℝ S (Φ (z s))∧DifferentiableAt ℝ E (Φ (z s))∧
        (∀ᶠ w in 𝓝 (z s),F (Φ w)=freeQuotientMeasuredSources P Q χ₀ κ w)∧
        (∀ᶠ w in 𝓝 (z s),S (Φ w)=rawAmplitudeRadiusStateChart vol G (freeQuotientAmplitudeRadiusChart w))∧
        O.response.σ*O.response.ta=O.response.N*(O.response.αa*O.response.jJ-O.response.αJ*O.response.ja)):
    let C:=B₄-γ*(1+4*L)^2/4
    let N:=γ*vol/(4*Real.pi*G)
    Tendsto (fun s=>(M s).hSS) l (𝓝 (2*G/(Real.pi*vol)))∧
      Tendsto (fun s=> -(M s).gibbsTT) l (𝓝 (Real.pi*vol*B₄/(2*G*C)))∧
      Tendsto (fun s=>(z s).1*(M s).gibbsTj) l (𝓝 (vol*γ*(1+4*L)/(8*G*C)))∧
      Tendsto (fun s=>(z s).1^2*(-(M s).gibbsjj/N)) l (𝓝 (1/(2*C))):=by
  let N:=γ*vol/(4*Real.pi*G)
  let Φ:=freeQuotientPhysicalHorizonChart H
  let R:=fun x:ℝ×ℝ=>freeQuotientHorizonRadius x.1 x.2
  let p:=fun x:ℝ×ℝ=>freeQuotientFixedEntropyCurvatureCoeff P x.1 x.2
  let q:=fun x:ℝ×ℝ=>freeQuotientFixedEntropyCurvatureCoeff Q x.1 x.2
  let Z:=fun x:ℝ×ℝ=>freeQuotientTemperatureRatioMinor P Q x.1 x.2
  let HSS:=fun x:ℝ×ℝ=>freeQuotientHeatStiffness N vol G (R x) (Z x) (p x) (q x)
  have Np:0<N:=by dsimp [N];positivity
  have Bp:0<B₄:=by
    have h:0≤γ*(1+4*L)^2/4:=by positivity
    linarith
  have near:=bald.eventually (actual_near_bald_complete_chart_gibbs_readouts
    (N:=N) (χ₀:=χ₀) (κ:=κ) Np vp gp γp.le Bcan PD QD HC Pslice Qslice)
  have read:∀ᶠ s in l,(M s).hSS=HSS (z s)∧
    -(M s).gibbsTT= -(Real.pi*vol*(R (z s))^4*p (z s))/(G*Z (z s))∧
    (z s).1*(M s).gibbsTj=vol*(R (z s))^3*q (z s)/(4*G*Real.sqrt (R (z s))*Z (z s))∧
    (z s).1^2*(-(M s).gibbsjj/N)=Real.pi*vol*(R (z s))^4*HSS (z s)/(2*G*Z (z s)):=by
    filter_upwards [near,obs] with s e ⟨an,pos,zero,F,S,E,O,m,FD,SD,ED,fr,sr,rec⟩
    obtain ⟨h,tt,tj,jj⟩:=e an pos zero F S E O FD SD ED fr sr rec
    rw [m]
    refine ⟨h,tt,tj,?_⟩
    rw [jj,h]
  have Hlim:=free_quotient_critical_heat_stiffness_limit vp gp γp Bp PD QD Pslice Qslice
  obtain ⟨Tlim,Mlim,Alim⟩:=free_quotient_critical_static_ensemble_response_limits vp gp γp Bcan PD QD Pslice Qslice
  exact ⟨(Hlim.comp bald).congr' (read.mono fun _ e=>e.1.symm),
    (Tlim.comp bald).congr' (read.mono fun _ e=>e.2.1.symm),
    (Mlim.comp bald).congr' (read.mono fun _ e=>e.2.2.1.symm),
    (Alim.comp bald).congr' (read.mono fun _ e=>e.2.2.2.symm)⟩

#print axioms actual_free_quotient_source_free_family_critical_gibbs_responses
end AdS4CFT3.Scalar.Thermal.Homogeneous
