import AdS4CFT3.DiskQESAngularPhaseLeadingQuartic

/-!
# Complete actual cubic QES entropy of an arbitrary finite real Fourier source

Every independent incoming phase and nonnegative integer
frequency is allowed. The proper physical Green modes, the
literal all-band mixed Euler expansion and signed phase
reflection, and the genuine phase-resolved weak Jacobi
pairing produce a single actual finite correcting graph.
That graph has finite physical measured energy, the true
physical-z renormalized entropy, local nonlinear geometric
cubic Euler cancellation, and the negative full mixed quartic
shape-entropy coefficient, not a decomposition into isolated
harmonic entropies. This is the fixed affine spatial model.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

theorem phase_finite_leading_stationary (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)):
    2*(∫x,fullQuad (measuredGraphR (phaseFiniteLeading s n α j))
      (measuredGraphA (phaseFiniteLeading s n α j)) x ∂diskMeasure)+
      affineSourceValue (phaseFiniteAffineForce s n α j) (phaseFiniteLeading s n α j)=0 := by
  have S:∀i∈s,MixedPhysicalModeResponse (n i) (j i) (nonnegativeLeadingResponse (n i) (j i)):=by
    intro i I
    exact (actual_nonnegative_leading_mode (n i) (J i I)).physical
  have H:=phase_finite_weak_cancellation s s n n α α j j (fun i=>nonnegativeLeadingResponse (n i) (j i)) J S
  let h:=phaseFiniteLeading s n α j
  change (∫x,fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR h) (measuredGraphA h) x ∂diskMeasure)+
      affineSourceValue (phaseFiniteAffineForce s n α j) h=0 at H
  have E:fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR h) (measuredGraphA h)=
      (fun x=>2*fullQuad (measuredGraphR h) (measuredGraphA h) x):=by
    funext x;unfold fullCross fullQuad crossDensity quadratic;ring
  rw [E,integral_const_mul] at H
  exact H

theorem actual_phase_finite_optimized_cubic_entropy (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)):
    ∃g:ℝ→ℝ→ℝ,
      PhysicalFiniteGraph g ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,jacobiPDE g t φ+cubicGraphEuler (phaseFiniteLeading s n α j) t φ=0) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,Tendsto (fun eps:ℝ=>
        (nonlinearGraphEuler (correctedGraph (phaseFiniteLeading s n α j) g eps) t φ-
          eps*jacobiPDE (phaseFiniteLeading s n α j) t φ)/eps^3) (𝓝[≠] (0:ℝ)) (𝓝 0)) ∧
      (∀eps>0,Tendsto
        (finiteGraphPhysicalEntropy (phaseFiniteAffineForce s n α j) (phaseFiniteLeading s n α j) g eps)
        (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+finiteGraphShapeEntropy (phaseFiniteAffineForce s n α j) (phaseFiniteLeading s n α j) g eps))) ∧
      Tendsto (fun eps:ℝ=>(finiteGraphShapeEntropy (phaseFiniteAffineForce s n α j) (phaseFiniteLeading s n α j) g eps+
        eps*(∫x,fullQuad (measuredGraphR (phaseFiniteLeading s n α j))
          (measuredGraphA (phaseFiniteLeading s n α j)) x ∂diskMeasure))/eps^3)
      (𝓝[>] (0:ℝ))
      (𝓝 (-(∫x,fullQuartic (measuredGraphR (phaseFiniteLeading s n α j))
        (measuredGraphA (phaseFiniteLeading s n α j)) x ∂diskMeasure))) := by
  classical
  let r:=mixedIndices s
  let q:=mixedIndexFreq n
  let β:=mixedIndexPhase n α
  let f:=nonnegativeMixedIndexSource n j
  have S (a:MixedIndex ι) (A:a∈r):MixedOutputEndpoint (q a:ℝ) (f a):=by
    rcases a with ⟨k,i,m,b⟩
    have E:k∈s ∧ i∈s ∧ m∈s ∧ b∈(Finset.univ:Finset (Fin 4)):=by
      simpa only [r,mixedIndices,Finset.product_eq_sprod,Finset.mem_product] using A
    exact nonnegative_band_endpoint (actual_nonnegative_leading_mode (n i) (J i E.2.1))
      (actual_nonnegative_leading_mode (n m) (J m E.2.2.1))
      (actual_nonnegative_leading_mode (n k) (J k E.1)) b
  have M (a:MixedIndex ι) (A:a∈r):Measurable (f a):=by
    rcases a with ⟨k,i,m,b⟩
    have E:k∈s ∧ i∈s ∧ m∈s ∧ b∈(Finset.univ:Finset (Fin 4)):=by
      simpa only [r,mixedIndices,Finset.product_eq_sprod,Finset.mem_product] using A
    exact positive_band_source_measurable (n i) (n m) (n k)
      (actual_nonnegative_leading_mode (n i) (J i E.2.1)).physical.heightMeasured
      (actual_nonnegative_leading_mode (n m) (J m E.2.2.1)).physical.heightMeasured
      (actual_nonnegative_leading_mode (n k) (J k E.1)).physical.heightMeasured b
  let u:MixedIndex ι→ℝ→ℝ:=fun a=>if A:a∈r then Classical.choose (mixed_physical_mode_response_exists (S a A) (M a A)) else fun _=>0
  have U (a:MixedIndex ι) (A:a∈r):MixedPhysicalModeResponse (q a) (f a) (u a):=by
    unfold u;rw [dif_pos A];exact Classical.choose_spec (mixed_physical_mode_response_exists (S a A) (M a A))
  let g:=phaseFiniteGraph r q β (fun a x=> -u a x)
  let h:=phaseFiniteLeading s n α j
  let force:=phaseFiniteAffineForce s n α j
  have H:=phase_finite_leading_physical_graph s n α j J
  have G:PhysicalFiniteGraph g:=phase_finite_physical_graph r q β (fun a x=> -f a x) (fun a x=> -u a x)
    (fun a A=>mixed_physical_neg (U a A))
  have E (t:ℝ) (T:t∈Ioo (0:ℝ) 1) (φ:ℝ):jacobiPDE g t φ+cubicGraphEuler h t φ=0:=by
    have P:=phase_finite_response_jacobi r q β (fun a x=> -f a x) (fun a x=> -u a x)
      (fun a A=>finite_response_neg (U a A).equation) T φ
    change jacobiPDE g t φ=∑a∈r, -(f a t)*cos ((q a:ℝ)*φ+β a) at P
    have Q:=phase_actual_finite_source_decomposition s n α j J T φ
    change cubicGraphEuler h t φ=∑a∈r,f a t*cos ((q a:ℝ)*φ+β a) at Q
    rw [P,Q];simp_rw [neg_mul,Finset.sum_neg_distrib];ring
  have R (t:ℝ) (T:t∈Ioo (0:ℝ) 1) (φ:ℝ):Tendsto (fun eps:ℝ=>
        (nonlinearGraphEuler (correctedGraph h g eps) t φ-eps*jacobiPDE h t φ)/eps^3) (𝓝[≠] (0:ℝ)) (𝓝 0):=
    physical_corrected_QES_residual H.jets G.jets T φ _ rfl (by linarith only [E t T φ])
  have F (eps : ℝ) (P:0<eps):Tendsto (finiteGraphPhysicalEntropy force h g eps)
      (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+finiteGraphShapeEntropy force h g eps)):=
    actual_finite_graph_physical_entropy force H G P
  have W3:=phase_finite_weak_cancellation s r n q α β j (fun a x=> -f a x) (fun a x=> -u a x) J
    (fun a A=>mixed_physical_neg (U a A))
  have W0:=phase_finite_leading_stationary s n α j J
  have Q:=phase_finite_leading_measured_quartic s n α j J
  have L:=actual_stationary_source_shape_entropy H.measuredR H.measuredA G.measuredR G.measuredA
    H.finiteQuad G.finiteQuad Q (affineSourceValue force h) (affineSourceValue force g) W3 W0
  exact ⟨g,G,E,R,F,L⟩




#print axioms phase_finite_leading_stationary
#print axioms actual_phase_finite_optimized_cubic_entropy
end AdS4CFT3.DiskQES.Angular
