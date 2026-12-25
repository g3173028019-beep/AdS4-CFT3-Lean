import AdS4CFT3.ThermalHairPolarDynamicHighAngularTipJointPotential
import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularAnnulus
import AdS4CFT3.ThermalHairPolarDynamicRobinCutoffJetContinuity

/-!
# Actual joint horizon positivity for a strong regular finite-hair tip

The one strengthened input is finite h=qforce/F, equivalent
to a finite regular compact KG gradient derivative. This
is kept explicit. All other coordinates come from the
physical nonextremal tip traces, and the real Robin shift
and its jet vanish on the supported near-horizon interval.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular.Tip
open Filter Set
open scoped Topology

theorem actual_angular_tip_positive
    {R g l μ κ a:ℝ} {d s Z p b M:ℝ→ℝ}
    (gp:0<g) (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (dp:∀r>R,0<d r) (ra:R<a)
    {h0:ℝ} (Strong:Tendsto (fun r=>forceRatio (physicalBackground d s Z p b M g r))
      (𝓝[>]R) (𝓝 h0)):
    ∀ᶠ v:ℝ×ℝ in 𝓝[>] R ×ˢ 𝓝[>] (0:ℝ),
      AngularPositive (physicalBackground d s Z p b M g v.1) v.2
        (robinTheta μ κ a v.1) (robinTau μ κ a v.1):=by
  obtain ⟨x0,X0,H0,F0,KG0⟩:=H.tip
  let Filt:Filter (ℝ×ℝ):=𝓝[>] R ×ˢ 𝓝[>] (0:ℝ)
  let B:=fun r=>physicalBackground d s Z p b M g r
  let A:=fun r=>fromBackground (B r)
  let A0:TipBackground:=⟨x0 0,x0 1,x0 2-l*x0 0,x0 3,h0,x0 5,g,x0 6⟩
  let x:=physicalCoordinates d s Z p b M g l
  have X:=tendsto_pi_nhds.mp X0
  have fr:Tendsto (Prod.fst:ℝ×ℝ→ℝ) Filt (𝓝[>]R):=tendsto_fst
  have fn:Tendsto (Prod.snd:ℝ×ℝ→ℝ) Filt (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have Eq(r:ℝ):B r=fromFixedCoordinates g l (x r):=(physical_background_from_fixed d s Z p b M g l r).symm
  have dLim:Tendsto (fun r=>(B r).d) (𝓝[>]R) (𝓝 A0.d):=by
    simpa only [Eq,fromFixedCoordinates,A0,x] using X 0
  have fLim:Tendsto (fun r=>(B r).F) (𝓝[>]R) (𝓝 A0.F):=by
    simpa only [Eq,fromFixedCoordinates,A0,x] using X 1
  have eLim:Tendsto (fun r=>(B r).e) (𝓝[>]R) (𝓝 A0.e):=by
    simpa only [Eq,fromFixedCoordinates,A0,x] using (X 2).sub ((X 0).const_mul l)
  have pLim:Tendsto (fun r=>(B r).P) (𝓝[>]R) (𝓝 A0.P):=by
    simpa only [Eq,fromFixedCoordinates,A0,x] using X 3
  have rhoLim:Tendsto (fun r=>(B r).rho) (𝓝[>]R) (𝓝 A0.rho):=by
    simpa only [Eq,fromFixedCoordinates,A0,x] using X 5
  have massLim:Tendsto (fun r=>(B r).mass) (𝓝[>]R) (𝓝 A0.mass):=by
    simpa only [Eq,fromFixedCoordinates,A0,x] using X 6
  have rp:=H.radius
  have rho0:Tendsto (fun r=>(B r).rho) (𝓝[>]R) (𝓝 ((R⁻¹)^2)):=
    ((show Tendsto (fun r:ℝ=>r) (𝓝[>]R) (𝓝 R) from tendsto_id.mono_left nhdsWithin_le_nhds).inv₀ rp.ne').pow 2
  have re:A0.rho=(R⁻¹)^2:=tendsto_nhds_unique rhoLim rho0
  have dr:0<A0.rho:=by rw [re];positivity
  have d0:0<A0.d:=by
    have dn:A0.d≠0:=H0.lapse
    have dle:0≤A0.d:=ge_of_tendsto dLim (by
      filter_upwards [self_mem_nhdsWithin] with r h
      exact (dp r h).le)
    exact lt_of_le_of_ne dle dn.symm
  have g0:0<A0.g:=gp
  have J:JointTip Filt (fun v=>A v.1) A0 Prod.snd:=
    ⟨dLim.comp fr,fLim.comp fr,eLim.comp fr,pLim.comp fr,Strong.comp fr,rhoLim.comp fr,
      tendsto_const_nhds,massLim.comp fr,fn⟩
  have fp:∀ᶠ v in Filt,0<(A v.1).F:=by
    filter_upwards [fr.eventually (self_mem_nhdsWithin : Ioi R∈𝓝[>] R)] with v h
    exact H.speed v.1 h
  have n0:∀ᶠ v:ℝ×ℝ in Filt,0≤v.2:=
    (tendsto_snd.eventually (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))).mono fun _ h=>h.le
  have T:Tendsto (fun v:ℝ×ℝ=>robinTheta μ κ a v.1) Filt (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [fr.eventually (Ioo_mem_nhdsGT ra)] with v h
    exact (robinTheta_zero_below h.2.le).symm
  have D:Tendsto (fun v:ℝ×ℝ=>robinTau μ κ a v.1) Filt (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [fr.eventually (Ioo_mem_nhdsGT ra)] with v h
    exact (robinTau_zero_below h.2).symm
  have U:=joint_tip_angular_positive J d0 g0 dr fp n0 T D
  filter_upwards [U,fr.eventually (self_mem_nhdsWithin : Ioi R∈𝓝[>]R)] with v h vr
  have d':(B v.1).d≠0:=(dp v.1 vr).ne'
  have f':(B v.1).F≠0:=(H.speed v.1 vr).ne'
  change AngularPositive (B v.1) v.2 _ _
  rw [←background_fromBackground (B v.1) d' f']
  exact h

#print axioms actual_angular_tip_positive
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular.Tip
