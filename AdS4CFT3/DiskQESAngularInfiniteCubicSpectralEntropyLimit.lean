import AdS4CFT3.DiskQESAngularInfiniteCubicActualSpectralReconstruction
import AdS4CFT3.DiskQESAngularPhysicalFourierEntropyLimit

/-!
# Exact physical-z entropy along the canonical reconstructed cubic QES
For fixed deformation amplitude lam, combine the actual
infinite leading shape with each true finite Fourier
truncation of its complete weak cubic response. These are
actual periodic nonlinear graphs; their actual measured
heights and physical gradient vectors converge to the
completed corrected shape. Each graph has a genuine
physical-z finite part. Taking that cutoff away at fixed
truncation and then the Fourier net limit gives the
full weak non-polynomial geometric entropy with the
specified bounded state Taylor entropy. The formula does
not presume an arbitrary QFT state's entropy is known or
claim the geometric cubic correction alone solves a
nonzero feedback state's full equation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualCubicSpectralCorrectedGraph (h g : ℝ→ℝ→ℝ) (lam : ℝ) :=
  sumPhysicalGraph (scalePhysicalGraph lam h) (scalePhysicalGraph (lam^3) g)

theorem actual_cubic_spectral_corrected_graph_physical {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (G : PhysicalFiniteGraph g) (lam : ℝ):
    PhysicalFiniteGraph (actualCubicSpectralCorrectedGraph h g lam):=
  physical_graph_add (physical_graph_scale lam H) (physical_graph_scale (lam^3) G)

theorem actual_cubic_spectral_corrected_graph_periodic {h g : ℝ→ℝ→ℝ} (H : CirclePeriodicGraph h)
    (G : CirclePeriodicGraph g) (lam : ℝ):
    CirclePeriodicGraph (actualCubicSpectralCorrectedGraph h g lam):=
  circle_periodic_sum (circle_periodic_scale lam H) (circle_periodic_scale (lam^3) G)

theorem actual_cubic_spectral_corrected_graph_vector {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (G : PhysicalFiniteGraph g) (lam : ℝ):
    diskEnergyVector (actual_cubic_spectral_corrected_graph_physical H G lam)=
      lam • diskEnergyVector H+lam^3 • diskEnergyVector G := by
  change diskEnergyVector (physical_graph_add (physical_graph_scale lam H) (physical_graph_scale (lam^3) G))=_
  rw [disk_energy_vector_add (physical_graph_scale lam H) (physical_graph_scale (lam^3) G),
    disk_energy_vector_scale lam H,disk_energy_vector_scale (lam^3) G]

theorem actual_cubic_spectral_graph_state_entropy {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (H : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (lam : ℝ)
    (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce) {eps : ℝ} (E : 0<eps):
    let h:=infiniteClosedGraph n α j
    let H0:=infinite_closed_graph_physical H.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
    let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
    let U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
    let v:=lam • diskEnergyVector H0+lam^3 • u
    let V:v∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).add_mem
      ((periodicPhysicalClosure H0 P).smul_mem lam (periodic_gradient_mem H0 P H0 P))
      ((periodicPhysicalClosure H0 P).smul_mem (lam^3) U)
    ∃(cs sn:ℕ+→ℝ→ℝ)
      (R:∀s:Finset ℕ+,PhysicalFiniteGraph (actualCubicSpectralCorrectedGraph h
        (actualFinitePhaseReconstruction (actualCubicMeanGraph h) s (fun q=>q.val) cs sn) lam)),
      (∀s,CirclePeriodicGraph (actualCubicSpectralCorrectedGraph h
        (actualFinitePhaseReconstruction (actualCubicMeanGraph h) s (fun q=>q.val) cs sn) lam)) ∧
      Tendsto (fun s=>diskEnergyVector (R s)) atTop (𝓝 v) ∧
      Tendsto (fun s=>diskPhysicalHeightL2 (R s)) atTop (𝓝 (physicalClosureHeight H0
        (periodic_gradient_closure_le H0 P V))) ∧
      (∀s,Tendsto (physicalStateFeedbackEntropy F K T (R s) eps) (𝓝[>] (0:ℝ))
        (𝓝 (-2*π/eps+actualFiniteStateFeedbackEntropy F K T (R s) eps))) ∧
      Tendsto (fun s=> -2*π/eps+actualFiniteStateFeedbackEntropy F K T (R s) eps) atTop
        (𝓝 (-2*π/eps+periodicWeakStateShapeEntropy H0 P F K T ⟨v,V⟩ eps)) := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  have H0:=infinite_closed_graph_physical H.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
  have U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
  let v:=lam • diskEnergyVector H0+lam^3 • u
  have V:v∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).add_mem
    ((periodicPhysicalClosure H0 P).smul_mem lam (periodic_gradient_mem H0 P H0 P))
    ((periodicPhysicalClosure H0 P).smul_mem (lam^3) U)
  obtain ⟨cs,sn,R,HC,HS,RP,L⟩:=actual_infinite_cubic_spectral_reconstruction H α O
  let r:=fun s:Finset ℕ+=>actual_cubic_spectral_corrected_graph_physical H0 (R s) lam
  have Q:∀s:Finset ℕ+,CirclePeriodicGraph (actualCubicSpectralCorrectedGraph h
      (actualFinitePhaseReconstruction (actualCubicMeanGraph h) s (fun q=>q.val) cs sn) lam):=
    fun s=>actual_cubic_spectral_corrected_graph_periodic P (RP s) lam
  have LL:Tendsto (fun s:Finset ℕ+=>diskEnergyVector (r s)) atTop (𝓝 v):=by
    have J:Tendsto (fun _ : Finset ℕ+=>lam • diskEnergyVector H0) atTop (𝓝 (lam • diskEnergyVector H0)):=tendsto_const_nhds
    apply (J.add (L.const_smul (lam^3))).congr
    intro s
    exact (actual_cubic_spectral_corrected_graph_vector H0 (R s) lam).symm
  have HL:=actual_periodic_physical_height_net_limit H0 P r Q V LL
  obtain ⟨C0,SL⟩:=actual_periodic_state_entropy_net_limit H0 P r Q V LL F K T E
  exact ⟨cs,sn,r,Q,LL,HL,C0,SL⟩

#print axioms actual_cubic_spectral_graph_state_entropy
end AdS4CFT3.DiskQES.Angular
