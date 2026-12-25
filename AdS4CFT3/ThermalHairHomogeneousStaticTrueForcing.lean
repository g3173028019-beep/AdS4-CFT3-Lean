import AdS4CFT3.ThermalHairHomogeneousActualStaticReconstruction
import AdS4CFT3.ThermalHairHomogeneousCanonicalJostData

/-!
# The true static thermal-charge forcing is a regular physical source

The independently conserved metric variation J contributes
2J(r φ')' to the actual zero-frequency scalar Jacobi equation.
This derivative is formed from the genuine background scalar
gradient p and its true one-sided horizon derivative, not
an externally prescribed forcing profile. It is continuous
outside, and its finite tip value is 2J(p₀+R p₁). Thus the
actual horizon Volterra kernel has a regular integrable
inhomogeneous source even for J≠0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology Interval

def actualStaticThermalLoad (P:PhysicalWeylProblem) (J:ℂ) (r:ℝ):ℂ:=
  2*J*((P.p r+r*deriv P.p r:ℝ):ℂ)

theorem actual_static_thermal_hair_slope_jet {P:PhysicalWeylProblem}
    (B:WeylBackground P) {r:ℝ} (hr:P.R<r):
    HasDerivAt (staticArealHairSlope (realLift P.p))
      ((P.p r+r*deriv P.p r:ℝ):ℂ) r:=by
  have I:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 r:=by
    simpa using (hasDerivAt_id' r).ofReal_comp
  have D:HasDerivAt (realLift P.p) (deriv (realLift P.p) r) r:=(B.geom.gradient r hr).differentiableAt.hasDerivAt
  have dp:DifferentiableAt ℝ P.p r:=by
    have E:=(Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (B.geom.gradient r hr)).differentiableAt
    change DifferentiableAt ℝ (fun t:ℝ=>(realLift P.p t).re) r at E
    simpa only [realLift,Complex.ofReal_re] using E
  have d:deriv (realLift P.p) r=((deriv P.p r:ℝ):ℂ):=(dp.hasDerivAt.ofReal_comp).deriv
  apply (I.fun_mul D).congr_deriv
  rw [d]
  unfold realLift
  push_cast
  ring

theorem actual_static_thermal_source_readout {P:PhysicalWeylProblem}
    (B:WeylBackground P) (J:ℂ) {r:ℝ} (hr:P.R<r):
    2*J*deriv (staticArealHairSlope (realLift P.p)) r=actualStaticThermalLoad P J r:=by
  rw [(actual_static_thermal_hair_slope_jet B hr).deriv]
  rfl

theorem actual_static_thermal_source_tip {P:PhysicalWeylProblem}
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M) (J:ℂ):
    Tendsto (actualStaticThermalLoad P J) (𝓝[>]P.R) (𝓝 (2*J*((p₀+P.R*p₁:ℝ):ℂ))):=by
  have I:Tendsto (fun r:ℝ=>r) (𝓝[>]P.R) (𝓝 P.R):=nhdsWithin_le_nhds
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (T.scalarTip.add (I.mul T.scalarNormal))).const_mul (2*J)

theorem actual_static_thermal_source_continuous {P:PhysicalWeylProblem}
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M) (J:ℂ):
    ContinuousOn (actualStaticThermalLoad P J) (Ioi P.R):=by
  have C:ContinuousOn P.p (Ioi P.R):=fun r hr=>(T.profileCont r hr).continuousWithinAt
  have D:ContinuousOn (deriv P.p) (Ioi P.R):=fun r hr=>(T.secondCont r hr).continuousWithinAt
  exact (Complex.continuous_ofReal.comp_continuousOn (C.add (continuousOn_id.mul D))).const_mul (2*J)

theorem actual_static_thermal_forcing_admissible {P:PhysicalWeylProblem} {τ:ℝ→ℝ}
    (A:ActualHomogeneousJostData P τ)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M) (J:ℂ):
    Jost.Admissible P.R (fun _=>1) (actualStaticThermalLoad P J) (Jost.principal P.s):=by
  intro b rb
  obtain ⟨c,cp,linear⟩:=A.background.slab_principal rb
  have C:=actual_static_thermal_source_continuous T J
  have F:=Jost.tipFill_cont (actual_static_thermal_source_tip T J) C
  obtain ⟨M,Mp,bounded⟩:=Jost.slab_bdd (R:=P.R) (b:=b) (F.mono (fun _ h=>h.1))
  refine ⟨c,M,rb,cp,Mp,continuousOn_const,C.mono (fun _ h=>h.1),
    (continuousOn_id.pow 2).mul (A.background.speed.mono (fun _ h=>h.1)),
    (fun _ _=>one_ne_zero),?_,?_,linear⟩
  · exact monotoneOn_const
  · intro r hr
    simpa only [Jost.tipFill,if_neg hr.1.ne'] using bounded r hr

theorem actual_static_thermal_homogeneous_admissible
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ):
    Jost.Admissible P.R (fun _=>1) (fun r=>(actualHomogeneousRadialLoad P r:ℂ)) (Jost.principal P.s):=by
  have H:=A.background.admissible (z:=0) (by simp)
  have W:Jost.phase (0:ℂ) τ=(fun _ : ℝ=>1):=by funext r;simp [Jost.phase]
  have V:Jost.load (0:ℂ) (actualHomogeneousRadialLoad P)=(fun r:ℝ=>(actualHomogeneousRadialLoad P r:ℂ)):=by
    funext r;simp [Jost.load]
  rwa [W,V] at H

#print axioms actual_static_thermal_source_readout
#print axioms actual_static_thermal_forcing_admissible
end AdS4CFT3.Scalar.Thermal.Homogeneous
