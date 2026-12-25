import AdS4CFT3.HydroElectricRNDyonicFixedSourceEnergy
import AdS4CFT3.HydroElectricRNDyonicPhysicalSourceUnits
/-!
# Scheme-independent pole skipping in fixed physical Fourier coordinates

Finite holographic counterterms can add a source-local analytic term
to the correlator; changing the metric component or source normalization
can rescale it. These changes move individual zero slopes, but cannot
erase a transverse intersection of source and vev divisors. The proof
recovers the derivative isomorphism from the actual source-chart germs.
-/
noncomputable section
open Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.MagneticCrossing

theorem Normal.linear_iso {F:Plane→Plane} {p:Plane} (g:Normal F p):
    ∃L:Plane≃L[ℂ]Plane,HasStrictFDerivAt F (L:Plane→L[ℂ]Plane) p:=by
  let d:=fderiv ℂ F p
  let e:=fderiv ℂ g.inverse 0
  have h:HasFDerivAt F d p:=g.analytic.differentiableAt.hasFDerivAt
  have j:HasFDerivAt g.inverse e 0:=g.inverseAnalytic.differentiableAt.hasFDerivAt
  have ji:HasFDerivAt g.inverse e (F p):=g.central ▸ j
  have hi:HasFDerivAt F d (g.inverse 0):=by rw [g.base];exact h
  have lid:HasFDerivAt (g.inverse ∘ F) (ContinuousLinearMap.id ℂ Plane) p:=
    (hasFDerivAt_id p).congr_of_eventuallyEq g.leftInv
  have rid:HasFDerivAt (F ∘ g.inverse) (ContinuousLinearMap.id ℂ Plane) 0:=
    (hasFDerivAt_id (0:Plane)).congr_of_eventuallyEq g.rightInv
  have D: e.comp d=ContinuousLinearMap.id ℂ Plane:=(ji.comp p h).unique lid
  have E: d.comp e=ContinuousLinearMap.id ℂ Plane:=(hi.comp 0 j).unique rid
  have hd:Function.LeftInverse e d:=fun y=>congrArg (fun L:Plane→L[ℂ]Plane=>L y) D
  have he:Function.RightInverse e d:=fun y=>congrArg (fun L:Plane→L[ℂ]Plane=>L y) E
  exact ⟨ContinuousLinearEquiv.ofBijective d (LinearMap.ker_eq_bot.mpr hd.injective)
    (LinearMap.range_eq_top.mpr he.surjective),g.analytic.hasStrictFDerivAt⟩

theorem Normal.contact {F:Plane→Plane} {p:Plane} (g:Normal F p) {θ δ:Plane→ℂ}
    (t:AnalyticAt ℂ θ p) (a:AnalyticAt ℂ δ p) (nz:θ p≠0):
    Nonempty (Normal (normalize F θ δ) p):=by
  obtain ⟨L,j⟩:=g.linear_iso
  exact contact_normal j g.analytic g.central t a nz

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.MagneticCrossing

namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
open Longitudinal Longitudinal.MagneticCrossing

/-- The only quantitative calibration needed is positivity of the total
electric representative and nonzero μ. μ is *not* the chemical
potential of the rotated pure-magnetic background. -/
theorem full_energy {μ c s:ℝ} (m:μ≠0) (unit:c^2+s^2=1) {θ δ:Param→ℂ}
    (t:AnalyticAt ℂ θ star) (a:AnalyticAt ℂ δ star) (scale:θ star≠0):
    Nonempty (Normal (normalize (measured (LabUnits.gain (3/5) μ) c s) θ δ) star):=by
  obtain ⟨G⟩:=physical_crossing (LabUnits.physical_gain (by norm_num : 0<(3/5:ℝ)) m).1 unit
  exact G.contact t a scale

theorem unit_radius {μ c s:ℝ} (electric:μ^2=3/5) (unit:c^2+s^2=1) {θ δ:Param→ℂ}
    (t:AnalyticAt ℂ θ star) (a:AnalyticAt ℂ δ star) (scale:θ star≠0):
    Nonempty (Normal (normalize (measured 1 c s) θ δ) star):=by
  obtain ⟨nz,g⟩:=LabUnits.representative (by norm_num : 0<(3/5:ℝ)) electric
  have full:=full_energy nz unit t a scale;simpa only [g] using full

/-- The measured retarded energy is never a source-independent value
at the chaos point, in any regular Brown–York scheme. -/
theorem lab_limits {μ c s:ℝ} (m:μ≠0) (unit:c^2+s^2=1) {θ δ:Param→ℂ}
    (t:AnalyticAt ℂ θ star) (a:AnalyticAt ℂ δ star) (scale:θ star≠0)
    (target:ℂ):
    let F:=normalize (measured (LabUnits.gain (3/5) μ) c s) θ δ
    ∃r:ℂ→Param,AnalyticAt ℂ r 0 ∧ r 0=star ∧
      ∀ᶠw in 𝓝[≠] (0:ℂ),(F (r w)).2≠0 ∧ (F (r w)).1/(F (r w)).2=target:=by
  dsimp only;obtain ⟨G⟩:=full_energy m unit t a scale
  obtain ⟨_,_,r,_,_,r0,e⟩:=readout G target
  refine ⟨_,r,r0,?_⟩
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w h n
  change w≠0 at n;rw [h.2.2];simp [n]

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
