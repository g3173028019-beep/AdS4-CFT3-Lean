import AdS4CFT3.DiskQESAngularCubicGalerkinMatrix

/-!
# Actual finite-energy Galerkin cubic correction of a full infinite response

The genuinely infinite leading shape supplies the mixed
cubic geometric weak work. Each invertible finite trial
Gram gives an actual physical third-order correcting graph,
with exact weak cubic cancellation on those trial modes.
Its correcting energy is uniformly bounded by B² Q(h),
independently of the chosen invertible Galerkin basis. The
actual εh+ε³g graph retains the exact physical-z entropy
and full cubic coefficient. The energy bound permits later
completion in the full weak energy space; it is not an
assertion of a pointwise nonlinear infinite Green inverse.
-/
noncomputable section
open Real Set Filter MeasureTheory Matrix
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cubic_galerkin_uniform_energy {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (J : ∀i,InteriorSource (j i)) (U : IsUnit (phaseResponseGram n α j).det):
    graphQuadValue (cubicGalerkinCorrection n α j h)≤B^2*graphQuadValue h := by
  let g:=cubicGalerkinCorrection n α j h
  have G:PhysicalFiniteGraph g:=phase_scaled_response_physical n α j J _
  have W:=actual_cubic_galerkin_self_work n α j J H B0 D U
  change 2*graphQuadValue g=cubicGraphWeakWork h g at W
  by_cases E:B=0
  · have A:=cubic_weak_work_weighted_young H G B0 D (show 0<(1:ℝ) by norm_num)
    rw [E,zero_mul] at A
    have Z:2*graphQuadValue g≤0:=W.trans_le ((le_abs_self _).trans A)
    rw [E];nlinarith only [Z]
  · have B1:0<B:=lt_of_le_of_ne B0 (Ne.symm E)
    have A:=cubic_weak_work_weighted_young H G B0 D B1
    have L:2*graphQuadValue g≤B*(B*graphQuadValue h+graphQuadValue g/B):=W.trans_le ((le_abs_self _).trans A)
    have R:B*(B*graphQuadValue h+graphQuadValue g/B)=B^2*graphQuadValue h+graphQuadValue g:=by field_simp [B1.ne'] <;> ring
    rw [R] at L
    linarith only [L]

theorem actual_infinite_cubic_galerkin_contract {q : ℕ→ℕ} {f : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (D : CommonSupportFourierData q f a b c C M) (β : ℕ→ℝ) (O : OrthogonalPhaseFamily q β)
    (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (J : ∀i,InteriorSource (j i)) (U : IsUnit (phaseResponseGram n α j).det):
    let h:=infiniteClosedGraph q β f
    let g:=cubicGalerkinCorrection n α j h
    let F:=infiniteClosedForce q β f
    PhysicalFiniteGraph g ∧
      graphQuadValue g≤(infinitePhysicalEnergySup a b c M)^2*graphQuadValue h ∧
      (∀i,graphCrossValue g (phaseResponseBasis n α j i)=cubicGraphWeakWork h (phaseResponseBasis n α j i)) ∧
      (∀eps>0,Tendsto (finiteGraphPhysicalEntropy F h g eps) (𝓝[>] (0:ℝ))
        (𝓝 (-2*π/eps+finiteGraphShapeEntropy F h g eps))) ∧
      Tendsto (fun eps:ℝ=>(finiteGraphShapeEntropy F h g eps+eps*graphQuadValue h)/eps^3)
        (𝓝[>] (0:ℝ)) (𝓝 (-graphQuarticValue h)) := by
  dsimp only
  let h:=infiniteClosedGraph q β f
  let g:=cubicGalerkinCorrection n α j h
  let F:=infiniteClosedForce q β f
  have H:=infinite_closed_graph_physical D.smooth β O
  have G:PhysicalFiniteGraph g:=phase_scaled_response_physical n α j J _
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
  have K:=cubic_galerkin_uniform_energy H B (fun x X=>actual_infinite_quad_uniform_bound D β X) n α j J U
  refine ⟨G,K,fun i=>actual_cubic_galerkin_basis_weak n α j J h U i,
    fun eps P=>actual_finite_graph_physical_entropy F H G P,?_⟩
  have W0:=infinite_actual_self_work D.smooth β O
  change 2*graphQuadValue h+affineSourceValue F h=0 at W0
  let d:=cubicGalerkinCoefficients n α j h
  have L:∀i∈Finset.univ,MixedPhysicalModeResponse (n i) (d i • j i) (nonnegativeLeadingResponse (n i) (d i • j i)):=
    fun i _=>(actual_nonnegative_leading_mode (n i) (interior_source_scale (J i) (d i))).physical
  have W:=infinite_actual_finite_test_weak D.smooth β O Finset.univ n α (fun i t=>d i*j i t)
    (fun i=>nonnegativeLeadingResponse (n i) (fun t=>d i*j i t)) L
  change graphCrossValue h g+affineSourceValue F g=0 at W
  have E:=actual_corrected_source_entropy H.measuredR H.measuredA G.measuredR G.measuredA H.finiteQuad G.finiteQuad
    (actual_infinite_quartic_integrable D β O) (affineSourceValue F h) (affineSourceValue F g)
  change Tendsto (fun eps:ℝ=>(finiteGraphShapeEntropy F h g eps-eps*(graphQuadValue h+affineSourceValue F h))/eps^3)
    (𝓝[>] (0:ℝ)) (𝓝 (-graphQuarticValue h+graphCrossValue h g+affineSourceValue F g)) at E
  rw [show graphQuadValue h+affineSourceValue F h= -graphQuadValue h by linarith only [W0],
      show -graphQuarticValue h+graphCrossValue h g+affineSourceValue F g= -graphQuarticValue h by linarith only [W]] at E
  apply E.congr;intro eps;ring

#print axioms cubic_galerkin_uniform_energy
#print axioms actual_infinite_cubic_galerkin_contract
end AdS4CFT3.DiskQES.Angular
