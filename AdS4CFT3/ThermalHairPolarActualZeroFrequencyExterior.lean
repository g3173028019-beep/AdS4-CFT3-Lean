import AdS4CFT3.ThermalHairPolarCanonicalZeroFrequencyPhysicalRows
import AdS4CFT3.ThermalHairPolarDynamicActualPhysicalRayGluing

/-! # The raw original zero-frequency exterior ray preserves the true static sector

At z=0 the polynomial five-cell evolution projects
literally onto the undivided original four-field static
Hamiltonian system. The raw shift solves its own
homogeneous scalar linear ODE, hence vanishes globally
from the actual zero-shift canonical incoming sample.
The physical near-tip solution and the same real
exterior ray overlap by ordinary uniqueness. Static
global admissibility is proved directly, without
setting z=0 in the divided nonstatic OnShell record.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex FiniteTransfer Window
open scoped Topology

theorem zero_polynomial_jet_is_static_jet
    {r:ℝ} (d s Z p b M g l:ℂ) {w:ℝ→Cell}
    (J:HasDerivAt w (polynomialVelocity r d s Z p b M g l 0 (w r)) r):
    StaticCore.Jets r (fun t=>staticProject (w t))
      (StaticCore.evolution r d s Z p b M g l (staticProject (w r))):=by
  rw [←zero_raw_polynomial_project]
  exact ⟨hasDerivAt_pi.mp J 0,hasDerivAt_pi.mp J 2,hasDerivAt_pi.mp J 3,hasDerivAt_pi.mp J 4⟩

theorem actual_zero_real_exterior_shift_vanishes
    {a h γ l:ℝ} {d s Z φ p:ℝ→ℝ}
    (H:RealExterior a d s Z φ p h) (v:Cell) (V0:v 1=0):
    ∀r≥a,H.chart.solution γ l 0 v r 1=0:=by
  let w:=H.chart.solution γ l 0 v
  let Q:=fun r:ℝ=>-(Z r:ℂ)/(s r:ℂ)
  let u:=fun r:ℝ=>w r 1
  have Sc:ContinuousOn (realLift s) (Ici a):=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun r:Ici a=>realLift s r)
    exact H.chart.speed.continuous.congr (fun x=>(H.realRows x).2.1)
  have Zc:ContinuousOn (realLift Z) (Ici a):=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun r:Ici a=>realLift Z r)
    exact H.chart.redshift.continuous.congr (fun x=>(H.realRows x).2.2.1)
  have sn(r:ℝ)(hr:r∈Ici a):(s r:ℂ)≠0:=by
    have n:=H.chart.speedNZ ⟨r,hr⟩
    rw [(H.realRows ⟨r,hr⟩).2.1] at n;exact n
  have Q0:ContinuousOn Q (Ici a):=Zc.neg.div Sc sn
  have U0:ContinuousOn u (Ici a):=(continuous_apply (1:Fin 5)).comp_continuousOn (RayGeometry.solution_continuousOn H.chart γ l 0 v)
  have J(r:ℝ)(hr:a<r):HasDerivAt u (Q r*u r) r:=by
    have j:=(H.chart.cauchy γ l 0 v).2 r hr
    obtain ⟨D,S,Z0,P,B,M⟩:=H.realRows ⟨r,hr.le⟩
    rw [RayGeometry.row,D,S,Z0,P,B,M] at j
    have t:=hasDerivAt_pi.mp j 1
    apply t.congr_deriv
    dsimp [Q,u,polynomialVelocity,pack]
    ring
  have ini:u a=0:=by
    dsimp [u,w];rw [(H.chart.cauchy γ l 0 v).1,V0]
  exact homogeneous_complex_ray_zero Q0 U0 J ini

theorem actual_real_zero_static_global_glue
    {R a t h γ l:ℝ} {d s Z φ p:ℝ→ℝ} (H:RealExterior a d s Z φ p h)
    (ra:R<a) (at':a<t) {u:ℝ→Cell}
    (J:∀r∈Ioo R t,HasDerivAt u
      (polynomialVelocity r (d r) (s r) (Z r) (p r) (quarticPrime h (φ r))
        (quarticHessian h (φ r)) γ l 0 (u r)) r)
    (V:∀r∈Ioo R t,u r 1=0):
    let w:=fun r:ℝ=>if r≤a then u r else H.chart.solution γ l 0 (u a) r
    (∀r>R,HasDerivAt w
      (polynomialVelocity r (d r) (s r) (Z r) (p r) (quarticPrime h (φ r))
        (quarticHessian h (φ r)) γ l 0 (w r)) r)∧
    (∀r>R,w r 1=0)∧
    (∀r>R,StaticCore.Jets r (fun x=>staticProject (w x))
      (StaticCore.evolution r (d r) (s r) (Z r) (p r) (quarticPrime h (φ r))
        (quarticHessian h (φ r)) γ l (staticProject (w r)))):=by
  let w:=fun r:ℝ=>if r≤a then u r else H.chart.solution γ l 0 (u a) r
  obtain ⟨b,ab,bt,agrees⟩:=H.polynomial_local_ray_agrees ra at' J
  have near(r:ℝ)(rb:r<b):w r=u r:=by
    by_cases h:r≤a
    · simp [w,h]
    · rw [show w r=H.chart.solution γ l 0 (u a) r by simp [w,h]]
      exact agrees r ⟨(lt_of_not_ge h).le,rb.le⟩
  have tail(r:ℝ)(ar:a<r):w r=H.chart.solution γ l 0 (u a) r:=by simp [w,ar.not_ge]
  have jet(r:ℝ)(hr:R<r):HasDerivAt w
      (polynomialVelocity r (d r) (s r) (Z r) (p r) (quarticPrime h (φ r))
          (quarticHessian h (φ r)) γ l 0 (w r)) r:=by
    by_cases rl:r<b
    · have A:=J r ⟨hr,rl.trans bt⟩
      rw [←near r rl] at A
      apply A.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds rl] with x hx
      exact near x hx
    · have ar:=ab.trans_le (le_of_not_gt rl)
      have A:=(H.chart.cauchy γ l 0 (u a)).2 r ar
      obtain ⟨D,S,Z0,P,B,M⟩:=H.realRows ⟨r,ar.le⟩
      rw [RayGeometry.row,D,S,Z0,P,B,M,←tail r ar] at A
      apply A.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ar] with x hx
      exact tail x hx
  have shift:=actual_zero_real_exterior_shift_vanishes (γ:=γ) (l:=l) H (u a) (V a ⟨ra,at'⟩)
  refine ⟨jet,?_,fun r hr=>zero_polynomial_jet_is_static_jet _ _ _ _ _ _ _ _ (jet r hr)⟩
  intro r hr
  change w r 1=0
  by_cases rl:r<b
  · rw [near r rl];exact V r ⟨hr,rl.trans bt⟩
  · have ar:=ab.trans_le (le_of_not_gt rl)
    rw [tail r ar];exact shift r ar.le

#print axioms actual_zero_real_exterior_shift_vanishes
#print axioms actual_real_zero_static_global_glue
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
