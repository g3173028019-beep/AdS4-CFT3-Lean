import AdS4CFT3.DiskQESAngularNonnegativeLeadingQuartic

/-!
# Actual nonnegative finite cosine-mode cubic physical QES entropy

Any finite set of nonnegative integer incoming modes has the
true appropriate radial, exceptional dipole, or ordinary
Green normalization. The all-band actual mixed source is
properly inverted. The same correcting finite physical graph
cancels the nonlinear geometric Euler residual, retains
true physical-z finite entropy, and has the negative entire
measured mixed quartic shape coefficient. This includes exact
interference with the nonzero central height radial branch,
not a spurious second axis Dirichlet condition or an isolated
harmonic approximation.

Scope: fixed affine spatial generalized entropy at cubic order.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

theorem nonnegative_finite_leading_stationary (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)):
    2*(∫x,fullQuad (measuredGraphR (nonnegativeFiniteLeading s n j))
      (measuredGraphA (nonnegativeFiniteLeading s n j)) x ∂diskMeasure)+
      affineSourceValue (finiteAffineForce s n j) (nonnegativeFiniteLeading s n j)=0 := by
  have S:∀i∈s,MixedPhysicalModeResponse (n i) (j i) (nonnegativeLeadingResponse (n i) (j i)):=by
    intro i I
    exact (actual_nonnegative_leading_mode (n i) (J i I)).physical
  have H:=nonnegative_finite_weak_cancellation s s n n j j (fun i=>nonnegativeLeadingResponse (n i) (j i)) J S
  let h:=nonnegativeFiniteLeading s n j
  change (∫x,fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR h) (measuredGraphA h) x ∂diskMeasure)+
      affineSourceValue (finiteAffineForce s n j) h=0 at H
  have E:fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR h) (measuredGraphA h)=
      (fun x=>2*fullQuad (measuredGraphR h) (measuredGraphA h) x):=by
    funext x;unfold fullCross fullQuad crossDensity quadratic;ring
  rw [E,integral_const_mul] at H
  exact H

theorem actual_nonnegative_finite_optimized_cubic_entropy (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)):
    ∃g:ℝ→ℝ→ℝ,
      PhysicalFiniteGraph g ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,jacobiPDE g t φ+cubicGraphEuler (nonnegativeFiniteLeading s n j) t φ=0) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,Tendsto (fun eps:ℝ=>
        (nonlinearGraphEuler (correctedGraph (nonnegativeFiniteLeading s n j) g eps) t φ-
          eps*jacobiPDE (nonnegativeFiniteLeading s n j) t φ)/eps^3) (𝓝[≠] (0:ℝ)) (𝓝 0)) ∧
      (∀eps>0,Tendsto
        (finiteGraphPhysicalEntropy (finiteAffineForce s n j) (nonnegativeFiniteLeading s n j) g eps)
        (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+finiteGraphShapeEntropy (finiteAffineForce s n j) (nonnegativeFiniteLeading s n j) g eps))) ∧
      Tendsto (fun eps:ℝ=>(finiteGraphShapeEntropy (finiteAffineForce s n j) (nonnegativeFiniteLeading s n j) g eps+
        eps*(∫x,fullQuad (measuredGraphR (nonnegativeFiniteLeading s n j))
          (measuredGraphA (nonnegativeFiniteLeading s n j)) x ∂diskMeasure))/eps^3)
      (𝓝[>] (0:ℝ))
      (𝓝 (-(∫x,fullQuartic (measuredGraphR (nonnegativeFiniteLeading s n j))
        (measuredGraphA (nonnegativeFiniteLeading s n j)) x ∂diskMeasure))) := by
  classical
  let r:=mixedIndices s
  let q:=mixedIndexFreq n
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
  let g:=finiteGraph r (fun a=>(q a:ℝ)) (fun a x=> -u a x)
  let h:=nonnegativeFiniteLeading s n j
  let force:=finiteAffineForce s n j
  have H:=nonnegative_finite_leading_physical_graph s n j J
  have G:PhysicalFiniteGraph g:=finite_physical_graph r q (fun a x=> -f a x) (fun a x=> -u a x)
    (fun a A=>mixed_physical_neg (U a A))
  have E (t:ℝ) (T:t∈Ioo (0:ℝ) 1) (φ:ℝ):jacobiPDE g t φ+cubicGraphEuler h t φ=0:=by
    have P:=finite_response_jacobi r q (fun a x=> -f a x) (fun a x=> -u a x)
      (fun a A=>finite_response_neg (U a A).equation) T φ
    change jacobiPDE g t φ=∑a∈r, -(f a t)*cos ((q a:ℝ)*φ) at P
    have Q:=nonnegative_finite_source_decomposition s n j J T φ
    change cubicGraphEuler h t φ=∑a∈r,f a t*cos ((q a:ℝ)*φ) at Q
    rw [P,Q];simp_rw [neg_mul,Finset.sum_neg_distrib];ring
  have R (t:ℝ) (T:t∈Ioo (0:ℝ) 1) (φ:ℝ):Tendsto (fun eps:ℝ=>
        (nonlinearGraphEuler (correctedGraph h g eps) t φ-eps*jacobiPDE h t φ)/eps^3) (𝓝[≠] (0:ℝ)) (𝓝 0):=
    physical_corrected_QES_residual H.jets G.jets T φ _ rfl (by linarith only [E t T φ])
  have F (eps : ℝ) (P:0<eps):Tendsto (finiteGraphPhysicalEntropy force h g eps)
      (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+finiteGraphShapeEntropy force h g eps)):=
    actual_finite_graph_physical_entropy force H G P
  have W3:=nonnegative_finite_weak_cancellation s r n q j (fun a x=> -f a x) (fun a x=> -u a x) J
    (fun a A=>mixed_physical_neg (U a A))
  have W0:=nonnegative_finite_leading_stationary s n j J
  have Q:=nonnegative_finite_leading_measured_quartic s n j J
  have L:=actual_stationary_source_shape_entropy H.measuredR H.measuredA G.measuredR G.measuredA
    H.finiteQuad G.finiteQuad Q (affineSourceValue force h) (affineSourceValue force g) W3 W0
  exact ⟨g,G,E,R,F,L⟩



#print axioms nonnegative_finite_leading_stationary
#print axioms actual_nonnegative_finite_optimized_cubic_entropy
end AdS4CFT3.DiskQES.Angular
