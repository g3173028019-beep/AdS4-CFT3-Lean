import AdS4CFT3.ThermalHairPolarDynamicPolynomialConstrainedRay
import AdS4CFT3.ThermalHairPolarUVExteriorJet

/-!
# The actual old ultraviolet ray is an original dynamical Einstein–KG solution

The polynomial ray uses the same physical coefficients
as the newer canonical phase. Its ordinary radius datum
is propagated globally by the entire original-name
matrix. Once its center Hamiltonian constraint is zero
the new exact rank-one constraint transport proves
original OnShell on the tail, no additional frequency-
dependent Schur inverse or separate matching hypothesis.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex FiniteTransfer DynamicChart
open scoped Topology

theorem RayGeometry.solution_continuousOn {a:ℝ} (H:RayGeometry a) (γ l z:ℂ) (v:Cell):
    ContinuousOn (H.solution γ l z v) (Ici a):=by
  intro r hr
  let b:=r+1
  have rb:r<b:=lt_add_one r
  have ab:a≤b:=hr.trans rb.le
  let W:=H.chosen ab γ l z v
  have C:ContinuousAt (extRad ab W) r:=(extRad_cont ab W).continuousAt
  apply C.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hr
  have ev : ∀ᶠ t:ℝ in 𝓝[Ici a] r,t<b := (show ∀ᶠ t:ℝ in 𝓝 r,t<b from Iio_mem_nhds rb).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,ev] with t ht₀ tb
  have ht:t∈Icc a b:=⟨ht₀,tb.le⟩
  rw [extRad_at W ht]
  exact H.box_value ab γ l z v ⟨t,ht⟩

theorem RealExterior.actual_onShell_from_constrained_center {R a g γ l:ℝ}
    {d s Z φ p:ℝ→ℝ} (H:RealExterior a d s Z φ p g)
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift (fun r=>quarticPrime g (φ r))) (realLift (fun r=>quarticHessian g (φ r))) γ)
    (ra:R<a) (Zn:∀r>R,Z r≠0) {z:ℂ} (zn:z≠0) (v:Cell)
    (D:diagonal a (d a) (s a) (Z a) (p a) (quarticPrime g (φ a)) γ l z v=0):
    OnShell a (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift (fun r=>quarticPrime g (φ r))) (realLift (fun r=>quarticHessian g (φ r))) γ l z
      (H.chart.solution γ l z v):=by
  have J:=H.chart.cauchy γ l z v
  apply polynomial_cauchy_ray_onShell G ra zn (fun r hr=>Complex.ofReal_ne_zero.mpr (Zn r hr))
    (RayGeometry.solution_continuousOn H.chart γ l z v)
  · intro r hr
    have e:=J.2 r hr
    obtain ⟨D,S,Z0,P,B,M⟩:=H.realRows ⟨r,hr.le⟩
    unfold RayGeometry.row at e
    rw [D,S,Z0,P,B,M] at e
    exact e
  · rw [J.1]
    exact D

#print axioms RealExterior.actual_onShell_from_constrained_center
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
