import AdS4CFT3.ThermalHairHomogeneousPhysicalFluxEndpoints
import AdS4CFT3.ThermalHairHomogeneousAngularConstraintClosure
import AdS4CFT3.ThermalHairJostIndicialExistence
import AdS4CFT3.ThermalHairJostJacobiSystem
import AdS4CFT3.ThermalHairJostRealFrequencyLimit

/-!
# The archived Jost construction now belongs to the original time-dependent homogeneous EKG

The older generic Jost equation used an independently supplied real
radial Sturm–Liouville load. Here its load is the actual one derived
from the exact time-dependent lambda=0 Einstein–KG equations,
including the actual derivative of the metric backreaction. The
original nonextremal geometric limits construct its Volterra
background on the whole physical exterior. The original selected
Jost family is then the actual normalized regular advanced
homogeneous scalar wave for every closed-half-plane nonzero
frequency, with regular first derivative and exact true optical
master readouts. Its positive-real-part parameters and finite-radius
physical initial data are holomorphic. This does not appeal to the
large historical ordered-family closure or to a formal lambda→0
limit of the coupled nonexceptional sector.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def actualHomogeneousRadialLoad (P:PhysicalWeylProblem) (r:ℝ):ℝ:=
  r^2*P.d r*P.M r+
    2*P.g*compactBackreactionSlope (physicalPath P.d P.s P.Z P.p P.b P.M P.g P.lam r)

theorem compact_homogeneous_backreaction_continuous (g l:ℝ):
    Continuous (fun x:Coordinates=>compactBackreactionSlope (fromCoordinates g l x)):=by
  unfold compactBackreactionSlope fromCoordinates E
  fun_prop

theorem actual_radial_load_Jost_background (P:PhysicalWeylProblem)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (B:WeylBackground P) {τ:ℝ→ℝ} (clock:∀r>P.R,HasDerivAt τ (1/P.s r) r):
    ∃u₀:ℝ,Jost.Background P.R k u₀ P.s (actualHomogeneousRadialLoad P) τ:=by
  obtain ⟨x,L,_,_,_⟩:=B.exterior.tip
  let u₀:=P.R^2*d₀*U₀+2*P.g*compactBackreactionSlope (fromCoordinates P.g P.lam x)
  have rd:Tendsto (fun r:ℝ=>r) (𝓝[>]P.R) (𝓝 P.R):=nhdsWithin_le_nhds
  have C1:ContinuousOn P.d (Ioi P.R):=fun r hr=>(T.lapseCont r hr).continuousWithinAt
  have C2:ContinuousOn P.M (Ioi P.R):=fun r hr=>(T.massCont r hr).continuousWithinAt
  have C3:ContinuousOn (fun r=>compactBackreactionSlope
      (fromCoordinates P.g P.lam (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r))) (Ioi P.R):=
    (compact_homogeneous_backreaction_continuous P.g P.lam).comp_continuousOn B.exterior.continuous
  have U:ContinuousOn (actualHomogeneousRadialLoad P) (Ioi P.R):=by
    apply ((((continuousOn_id.pow 2).mul C1).mul C2).add ((continuousOn_const (c:=2*P.g)).mul C3)).congr
    intro r hr
    change actualHomogeneousRadialLoad P r=r^2*P.d r*P.M r+2*P.g*compactBackreactionSlope (fromCoordinates P.g P.lam (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r))
    rw [physical_normalized_data]
    rfl
  have back:=((compact_homogeneous_backreaction_continuous P.g P.lam).tendsto x).comp L
  have t:Tendsto (actualHomogeneousRadialLoad P) (𝓝[>]P.R) (𝓝 u₀):=by
    apply ((((rd.pow 2).mul T.lapseTip).mul T.massTip).add (back.const_mul (2*P.g))).congr'
    filter_upwards with r
    change r^2*P.d r*P.M r+2*P.g*compactBackreactionSlope (fromCoordinates P.g P.lam (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r))=actualHomogeneousRadialLoad P r
    rw [physical_normalized_data]
    rfl
  refine ⟨u₀,T.radius,T.gravity,(fun r hr=>(T.speedCont r hr).continuousWithinAt),
    T.speed,T.speedRatio,U,t,?_⟩
  intro r hr
  simpa only [one_div] using clock r hr

theorem actual_homogeneous_master_Jost_load (B:WeylBackground P)
    {r:ℝ} (hr:P.R<r) (z:ℂ) (v:ℝ→ℂ):
    masterLoad P.g z (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.M) v r=
      ((actualHomogeneousRadialLoad P r:ℂ)+z^2*(Jost.density P.s r:ℂ))*v r:=by
  unfold masterLoad
  rw [(actual_backreaction_weight_derivative B hr).deriv]
  unfold actualHomogeneousRadialLoad Jost.density realLift
  push_cast
  ring

theorem actual_homogeneous_master_iff_Jost_static (B:WeylBackground P) (z:ℂ)
    (v:ℝ→ℂ) (V:∀r>P.R,DifferentiableAt ℝ v r):
    HomogeneousMasterRow P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p)
      (realLift P.M) v (deriv v)↔Jost.StaticWave P.R (z^2) P.s (actualHomogeneousRadialLoad P) v:=by
  have momentum:scalarMomentum (realLift P.s) (deriv v)=Jost.momentum (Jost.principal P.s) v:=by
    funext r
    unfold scalarMomentum Jost.momentum Jost.principal realLift
    push_cast
    rfl
  constructor
  · intro H
    refine ⟨V,?_⟩
    intro r hr
    have J:=H r hr
    rwa [momentum,actual_homogeneous_master_Jost_load B hr z v] at J
  · intro H r hr
    rw [momentum,actual_homogeneous_master_Jost_load B hr z v]
    exact H.kg r hr

theorem actual_homogeneous_Jost_selected_physical
    (P:PhysicalWeylProblem) (B:WeylBackground P)
    {Rk d₀ p₀ p₁ l₀ B₀ U₀ u₀:ℝ}
    (T:HorizonLimits P.R Rk d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {τ:ℝ→ℝ} (G:Jost.Background P.R Rk u₀ P.s (actualHomogeneousRadialLoad P) τ)
    (a:ℂ) {z:ℂ} (zp:0≤z.re):
    let h:=Jost.selected G a z
    let v:=Jost.staticField z τ h
    let ψ:=masterField v
    let η:=masterOpticalNormal (realLift P.s) v (deriv v)
    let b:=fun r:ℝ=>(r:ℂ)*h r
    let c:=fun r:ℝ=>h r+(r:ℂ)*deriv h r
    OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.M) ψ η∧
    HomogeneousAdvancedTrace P.R P.s τ z ψ η b c
      ((P.R:ℂ)*a) (a+(P.R:ℂ)*Jost.indicial P.R Rk u₀ z a):=by
  let h:=Jost.selected G a z
  let v:=Jost.staticField z τ h
  let ψ:=masterField v
  let η:=masterOpticalNormal (realLift P.s) v (deriv v)
  let b:=fun r:ℝ=>(r:ℂ)*h r
  let c:=fun r:ℝ=>h r+(r:ℂ)*deriv h r
  obtain ⟨E,M⟩:=Jost.selected_spec G a zp
  have S:Jost.StaticWave P.R (z^2) P.s (actualHomogeneousRadialLoad P) v:=M.static G
  have K:HomogeneousMasterRow P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p)
      (realLift P.M) v (deriv v):=(actual_homogeneous_master_iff_Jost_static B z v S.field).mpr S
  have O:=homogeneous_master_to_optical (actual_homogeneous_background B)
    (fun r hr=>(S.field r hr).hasDerivAt) K
  have h0:Tendsto h (𝓝[>]P.R) (𝓝 a):=E.horizon ▸
    E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1:=E.regular_derivative G zp
  have r0:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]P.R) (𝓝 (P.R:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp nhdsWithin_le_nhds
  refine ⟨O,⟨r0.mul h0,h0.add (r0.mul h1),?_,?_⟩⟩
  · filter_upwards with r
    unfold masterField Jost.staticField Jost.clockFactor
    ring
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have sn: P.s r≠0:=(T.speed r hr).ne'
    have rn:r≠0:=(T.radius.trans hr).ne'
    unfold masterOpticalNormal scalarMomentum realLift
    rw [(Jost.staticField_jet G M hr).deriv]
    unfold Jost.staticField Jost.clockFactor
    field_simp [Complex.ofReal_ne_zero.mpr sn,Complex.ofReal_ne_zero.mpr rn] <;> ring

theorem actual_homogeneous_normalized_ingoing_exists
    (P:PhysicalWeylProblem) (B:WeylBackground P)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {τ:ℝ→ℝ} (clock:∀r>P.R,HasDerivAt τ (1/P.s r) r):
    ∃(ψ η b c:ℂ→ℝ→ℂ)(cH:ℂ→ℂ),
      (∀z:ℂ,0≤z.re→
        OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.M) (ψ z) (η z)∧
        HomogeneousAdvancedTrace P.R P.s τ z (ψ z) (η z) (b z) (c z) P.R (cH z))∧
      (∀x>P.R,∀z:ℂ,0<z.re→AnalyticAt ℂ (fun v=>ψ v x) z∧AnalyticAt ℂ (fun v=>η v x) z):=by
  obtain ⟨u₀,G⟩:=actual_radial_load_Jost_background P T B clock
  let h:=Jost.selected G 1
  let v:=fun z=>Jost.staticField z τ (h z)
  let ψ:=fun z=>masterField (v z)
  let η:=fun z=>masterOpticalNormal (realLift P.s) (v z) (deriv (v z))
  let b:=fun (z:ℂ) (r:ℝ)=>(r:ℂ)*h z r
  let c:=fun (z:ℂ) (r:ℝ)=>h z r+(r:ℂ)*deriv (h z) r
  let cH:=fun z=>1+(P.R:ℂ)*Jost.indicial P.R k u₀ z 1
  refine ⟨ψ,η,b,c,cH,?_,?_⟩
  · intro z zp
    simpa only [mul_one,ψ,η,b,c,cH,h,v] using actual_homogeneous_Jost_selected_physical P B T G 1 zp
  · intro r hr z zp
    have ha:=Jost.selected_analytic G 1 zp hr.le
    have hd:=Jost.selected_slope_analytic G 1 zp hr
    have phase:AnalyticAt ℂ (fun z:ℂ=>Complex.exp (z*(τ r:ℂ))) z:=by fun_prop
    have va:AnalyticAt ℂ (fun z=>v z r) z:=phase.mul ha
    have da:AnalyticAt ℂ (fun z:ℂ=>Complex.exp (z*(τ r:ℂ))*
        (deriv (h z) r+z*(P.s r:ℂ)⁻¹*h z r)) z:=by
      apply phase.mul
      exact hd.add ((analyticAt_id.mul analyticAt_const).mul ha)
    have actualDerivative:AnalyticAt ℂ (fun z=>deriv (v z) r) z:=by
      apply da.congr
      have pos:∀ᶠ w:ℂ in 𝓝 z,0<w.re:=
        Complex.continuous_re.continuousAt.tendsto.eventually (Ioi_mem_nhds zp)
      filter_upwards [pos] with w wp
      have M:=(Jost.selected_spec G 1 wp.le).2
      exact (Jost.staticField_jet G M hr).deriv.symm
    refine ⟨analyticAt_const.mul va,?_⟩
    unfold η masterOpticalNormal scalarMomentum realLift
    exact (analyticAt_const.mul va).add ((analyticAt_const.mul actualDerivative).div analyticAt_const
      (Complex.ofReal_ne_zero.mpr (T.radius.trans hr).ne'))

#print axioms actual_homogeneous_master_iff_Jost_static
#print axioms actual_homogeneous_Jost_selected_physical
#print axioms actual_homogeneous_normalized_ingoing_exists
end AdS4CFT3.Scalar.Thermal.Homogeneous
