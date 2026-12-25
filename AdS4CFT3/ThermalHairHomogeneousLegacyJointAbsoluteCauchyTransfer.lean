import AdS4CFT3.ThermalHairHomogeneousLegacyMovingExteriorChart

/-! # Original actual moving-point source data transferred to one absolute radius

The original real-family exterior geometry on the moving
annulus is continuous jointly. Its true radius enters the
polynomial Cauchy propagator, so any actual stationary
normalization at a fixed moving distance gives continuous
data at a common absolute radius. This construction
works for arbitrary continuous background and frequency
maps; in particular, the closed causal half-plane is
allowed as the frequency parameter space.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Frequency Polar.FiniteTransfer
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X}

theorem actual_original_moving_chart_parameter_comp
    {R:ℝ→ℝ} {γ lam μ h a c b:ℝ} {m χ φ:QBFArealChart→ℝ}
    (H:∀u,OriginalMovingRealExterior R γ lam μ h a m χ φ u)
    (J:JointExteriorChartContinuity (fun u=>shiftedRayChart (R u) a c (H u).chart) b)
    (s:X→ℝ) (sc:ContinuousAt s x0) (sb:s x0=b):
    JointExteriorChartContinuity (fun x=>shiftedRayChart (R (s x)) a c (H (s x)).chart) x0:=by
  rw [←sb] at J
  let F:=fun w:X×Icc a c=>(s w.1,w.2)
  have L (t:Icc a c):Tendsto F (𝓝 (x0,t)) (𝓝 (s x0,t)):=
    ((sc.comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt).tendsto
  exact ⟨fun t=>(J.radius t).tendsto.comp (L t),fun t=>(J.lapse t).tendsto.comp (L t),
    fun t=>(J.speed t).tendsto.comp (L t),fun t=>(J.redshift t).tendsto.comp (L t),
    fun t=>(J.slope t).tendsto.comp (L t),fun t=>(J.potential t).tendsto.comp (L t),fun t=>(J.mass t).tendsto.comp (L t)⟩

def originalAbsoluteCauchy {R:ℝ→ℝ} {γ lam μ h a:ℝ} {m χ φ:QBFArealChart→ℝ}
    (H:∀u,OriginalMovingRealExterior R γ lam μ h a m χ φ u)
    (s:X→ℝ) (z:X→ℂ) (v:X→Cell) (c:ℝ) (x:X):Cell:=
  (H (s x)).chart.solution γ lam (z x) (v x) c

theorem actual_original_moving_to_absolute_cauchy_continuity
    {R δ:ℝ→ℝ} {b γ lam μ h a c e:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (ap:0<a) (ac:a≤c) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ u in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom u (δ u))
    (H:∀u,OriginalMovingRealExterior R γ lam μ h a m χ φ u)
    (s:X→ℝ) (sc:ContinuousAt s x0) (sb:s x0=b)
    (z:X→ℂ) (Z:ContinuousAt z x0) (v:X→Cell) (V0:ContinuousAt v x0)
    (e0:1+a<e) (e1:e<1+c):
    ContinuousAt (originalAbsoluteCauchy H s z v e) x0:=by
  have J:=actual_original_joint_moving_exterior_chart (c:=c) gp ap Rc Rb D E H
  have K:=actual_original_moving_chart_parameter_comp H J s sc sb
  have R0:ContinuousAt R (s x0):=by rw [sb];exact Rc
  have RR:ContinuousAt (fun x=>R (s x)) x0:=R0.comp sc
  have L:R (s x0)+a<e:=by rw [sb,Rb];exact e0
  have U:e<R (s x0)+c:=by rw [sb,Rb];exact e1
  exact actual_moving_ray_at_common_absolute_radius ac (fun x=>R (s x)) (fun x=>(H (s x)).chart) RR K
    (fun _=>γ) (fun _=>lam) z continuousAt_const continuousAt_const Z v V0 L U

#print axioms actual_original_moving_to_absolute_cauchy_continuity
end AdS4CFT3.Scalar.Thermal.Homogeneous
