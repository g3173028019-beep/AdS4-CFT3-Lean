import AdS4CFT3.DiskQESAngularPositiveLeadingQuartic

/-!
# Actual cubic physical entropy of finite mixtures including dipoles

Incoming positive integer modes include the actual exceptional
dipole response, with its own Green inverse. The four-band
mixed source endpoints retain the exact resonant cancellation.
The same finite physical correcting graph cancels the actual
cubic Euler residual and the affine cross term, has finite
true physical-z entropy at every fixed coupling, and produces
the full measured mixed quartic coefficient including dipoles.

Scope: fixed affine spatial generalized entropy, not a general
global all-orders quantum extremal surface theorem.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

theorem positive_finite_leading_stationary (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,0<n i) (J : ∀i∈s,InteriorSource (j i)):
    2*(∫x,fullQuad (measuredGraphR (positiveFiniteLeading s n j))
      (measuredGraphA (positiveFiniteLeading s n j)) x ∂diskMeasure)+
      affineSourceValue (finiteAffineForce s n j) (positiveFiniteLeading s n j)=0 := by
  have S:∀i∈s,MixedPhysicalModeResponse (n i) (j i) (positiveLeadingResponse (n i) (j i)):=by
    intro i I
    exact (actual_positive_leading_mode (N i I) (J i I)).physical
  have H:=positive_finite_weak_cancellation s s n n j j (fun i=>positiveLeadingResponse (n i) (j i)) N J S
  let h:=positiveFiniteLeading s n j
  change (∫x,fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR h) (measuredGraphA h) x ∂diskMeasure)+
      affineSourceValue (finiteAffineForce s n j) h=0 at H
  have E:fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR h) (measuredGraphA h)=
      (fun x=>2*fullQuad (measuredGraphR h) (measuredGraphA h) x):=by
    funext x;unfold fullCross fullQuad crossDensity quadratic;ring
  rw [E,integral_const_mul] at H
  exact H

theorem actual_positive_finite_optimized_cubic_entropy (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,0<n i) (J : ∀i∈s,InteriorSource (j i)):
    ∃g:ℝ→ℝ→ℝ,
      PhysicalFiniteGraph g ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,jacobiPDE g t φ+cubicGraphEuler (positiveFiniteLeading s n j) t φ=0) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,Tendsto (fun eps:ℝ=>
        (nonlinearGraphEuler (correctedGraph (positiveFiniteLeading s n j) g eps) t φ-
          eps*jacobiPDE (positiveFiniteLeading s n j) t φ)/eps^3) (𝓝[≠] (0:ℝ)) (𝓝 0)) ∧
      (∀eps>0,Tendsto
        (finiteGraphPhysicalEntropy (finiteAffineForce s n j) (positiveFiniteLeading s n j) g eps)
        (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+finiteGraphShapeEntropy (finiteAffineForce s n j) (positiveFiniteLeading s n j) g eps))) ∧
      Tendsto (fun eps:ℝ=>(finiteGraphShapeEntropy (finiteAffineForce s n j) (positiveFiniteLeading s n j) g eps+
        eps*(∫x,fullQuad (measuredGraphR (positiveFiniteLeading s n j))
          (measuredGraphA (positiveFiniteLeading s n j)) x ∂diskMeasure))/eps^3)
      (𝓝[>] (0:ℝ))
      (𝓝 (-(∫x,fullQuartic (measuredGraphR (positiveFiniteLeading s n j))
        (measuredGraphA (positiveFiniteLeading s n j)) x ∂diskMeasure))) := by
  classical
  let r:=mixedIndices s
  let q:=mixedIndexFreq n
  let f:=positiveMixedIndexSource n j
  have S (a:MixedIndex ι) (A:a∈r):MixedOutputEndpoint (q a:ℝ) (f a):=by
    rcases a with ⟨k,i,m,b⟩
    have E:k∈s ∧ i∈s ∧ m∈s ∧ b∈(Finset.univ:Finset (Fin 4)):=by
      simpa only [r,mixedIndices,Finset.product_eq_sprod,Finset.mem_product] using A
    exact positive_band_endpoint (actual_positive_leading_mode (N i E.2.1) (J i E.2.1))
      (actual_positive_leading_mode (N m E.2.2.1) (J m E.2.2.1))
      (actual_positive_leading_mode (N k E.1) (J k E.1)) b
  have M (a:MixedIndex ι) (A:a∈r):Measurable (f a):=by
    rcases a with ⟨k,i,m,b⟩
    have E:k∈s ∧ i∈s ∧ m∈s ∧ b∈(Finset.univ:Finset (Fin 4)):=by
      simpa only [r,mixedIndices,Finset.product_eq_sprod,Finset.mem_product] using A
    exact positive_band_source_measurable (n i) (n m) (n k)
      (actual_positive_leading_mode (N i E.2.1) (J i E.2.1)).physical.heightMeasured
      (actual_positive_leading_mode (N m E.2.2.1) (J m E.2.2.1)).physical.heightMeasured
      (actual_positive_leading_mode (N k E.1) (J k E.1)).physical.heightMeasured b
  let u:MixedIndex ι→ℝ→ℝ:=fun a=>if A:a∈r then Classical.choose (mixed_physical_mode_response_exists (S a A) (M a A)) else fun _=>0
  have U (a:MixedIndex ι) (A:a∈r):MixedPhysicalModeResponse (q a) (f a) (u a):=by
    unfold u;rw [dif_pos A];exact Classical.choose_spec (mixed_physical_mode_response_exists (S a A) (M a A))
  let g:=finiteGraph r (fun a=>(q a:ℝ)) (fun a x=> -u a x)
  let h:=positiveFiniteLeading s n j
  let force:=finiteAffineForce s n j
  have H:=positive_finite_leading_physical_graph s n j N J
  have G:PhysicalFiniteGraph g:=finite_physical_graph r q (fun a x=> -f a x) (fun a x=> -u a x)
    (fun a A=>mixed_physical_neg (U a A))
  have E (t:ℝ) (T:t∈Ioo (0:ℝ) 1) (φ:ℝ):jacobiPDE g t φ+cubicGraphEuler h t φ=0:=by
    have P:=finite_response_jacobi r q (fun a x=> -f a x) (fun a x=> -u a x)
      (fun a A=>finite_response_neg (U a A).equation) T φ
    change jacobiPDE g t φ=∑a∈r, -(f a t)*cos ((q a:ℝ)*φ) at P
    have Q:=positive_finite_source_decomposition s n j N J T φ
    change cubicGraphEuler h t φ=∑a∈r,f a t*cos ((q a:ℝ)*φ) at Q
    rw [P,Q];simp_rw [neg_mul,Finset.sum_neg_distrib];ring
  have R (t:ℝ) (T:t∈Ioo (0:ℝ) 1) (φ:ℝ):Tendsto (fun eps:ℝ=>
        (nonlinearGraphEuler (correctedGraph h g eps) t φ-eps*jacobiPDE h t φ)/eps^3) (𝓝[≠] (0:ℝ)) (𝓝 0):=
    physical_corrected_QES_residual H.jets G.jets T φ _ rfl (by linarith only [E t T φ])
  have F (eps : ℝ) (P:0<eps):Tendsto (finiteGraphPhysicalEntropy force h g eps)
      (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+finiteGraphShapeEntropy force h g eps)):=
    actual_finite_graph_physical_entropy force H G P
  have W3:=positive_finite_weak_cancellation s r n q j (fun a x=> -f a x) (fun a x=> -u a x) N J
    (fun a A=>mixed_physical_neg (U a A))
  have W0:=positive_finite_leading_stationary s n j N J
  have Q:=positive_finite_leading_measured_quartic s n j N J
  have L:=actual_stationary_source_shape_entropy H.measuredR H.measuredA G.measuredR G.measuredA
    H.finiteQuad G.finiteQuad Q (affineSourceValue force h) (affineSourceValue force g) W3 W0
  exact ⟨g,G,E,R,F,L⟩


#print axioms positive_finite_leading_stationary
#print axioms actual_positive_finite_optimized_cubic_entropy
end AdS4CFT3.DiskQES.Angular
