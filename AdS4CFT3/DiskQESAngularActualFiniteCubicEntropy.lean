import AdS4CFT3.DiskQESAngularActualFiniteGeneratedEntropy
import AdS4CFT3.DiskQESAngularFiniteWeakStationarity
import AdS4CFT3.DiskQESAngularFiniteLeadingQuartic

/-!
# Complete actual cubic weak-stationary entropy of finite mixed QES modes

For a finite group of ordinary integer incoming angular modes
n_i>=2 with continuous compact-interior affine entropy forces,
the actual full mixed cubic source is derived and all output
bands are inverted with their proper physical Green kernels.
The genuine correcting graph has full measured finite energy,
actual UV trace, true local geometric Euler cancellation,
and exact physical-z renormalized finite entropy at fixed positive
coupling. Full arbitrary-mode orthogonality and true radial weak
stationarity cancel the affine source cross terms. Thus its cubic
shape-entropy coefficient is the negative full measured quartic
of the original mixed leading graph, including all interference
terms rather than a sum of pure-mode coefficients.

This endpoint is the fixed affine spatial generalized-entropy
model. It does not assert a global all-orders QES or arbitrary
unknown-state QFT entropy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

theorem actual_ordinary_physical_mode_response {n : ℕ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j):
    MixedPhysicalModeResponse n j (response n j) := by
  have Q:1<(n:ℝ):=by exact_mod_cast N
  have M:MixedModeResponse n j (response n j):=by
    refine ⟨response_radial_C2 Q J,?_⟩
    intro t T;exact response_equation Q J T
  exact ⟨M,response_continuous_closed Q J,response_measurable n J,
    response_uniform_cubic_bound Q J,(response_measured_quad_quartic Q J).1⟩

theorem actual_finite_leading_stationary (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,2≤n i) (J : ∀i∈s,InteriorSource (j i)):
    2*(∫x,fullQuad (measuredGraphR (actualFiniteLeading s n j))
      (measuredGraphA (actualFiniteLeading s n j)) x ∂diskMeasure)+
      affineSourceValue (finiteAffineForce s n j) (actualFiniteLeading s n j)=0 := by
  have S:∀i∈s,MixedPhysicalModeResponse (n i) (j i) (response (n i) (j i)):=by
    intro i I;have P:1<n i:=by have H:=N i I;omega
    exact actual_ordinary_physical_mode_response P (J i I)
  have H:=actual_finite_weak_cancellation s s n n j j (fun i=>response (n i) (j i)) N J S
  let h:=actualFiniteLeading s n j
  change (∫x,fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR h) (measuredGraphA h) x ∂diskMeasure)+
      affineSourceValue (finiteAffineForce s n j) h=0 at H
  have E:fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR h) (measuredGraphA h)=
      (fun x=>2*fullQuad (measuredGraphR h) (measuredGraphA h) x):=by
    funext x;unfold fullCross fullQuad crossDensity quadratic;ring
  rw [E,integral_const_mul] at H
  exact H

theorem actual_finite_optimized_cubic_entropy (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,2≤n i) (J : ∀i∈s,InteriorSource (j i)):
    ∃g:ℝ→ℝ→ℝ,
      PhysicalFiniteGraph g ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,jacobiPDE g t φ+cubicGraphEuler (actualFiniteLeading s n j) t φ=0) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,Tendsto (fun eps:ℝ=>
        (nonlinearGraphEuler (correctedGraph (actualFiniteLeading s n j) g eps) t φ-
          eps*jacobiPDE (actualFiniteLeading s n j) t φ)/eps^3) (𝓝[≠] (0:ℝ)) (𝓝 0)) ∧
      (∀eps>0,Tendsto
        (finiteGraphPhysicalEntropy (finiteAffineForce s n j) (actualFiniteLeading s n j) g eps)
        (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+finiteGraphShapeEntropy (finiteAffineForce s n j) (actualFiniteLeading s n j) g eps))) ∧
      Tendsto (fun eps:ℝ=>(finiteGraphShapeEntropy (finiteAffineForce s n j) (actualFiniteLeading s n j) g eps+
        eps*(∫x,fullQuad (measuredGraphR (actualFiniteLeading s n j))
          (measuredGraphA (actualFiniteLeading s n j)) x ∂diskMeasure))/eps^3)
      (𝓝[>] (0:ℝ))
      (𝓝 (-(∫x,fullQuartic (measuredGraphR (actualFiniteLeading s n j))
        (measuredGraphA (actualFiniteLeading s n j)) x ∂diskMeasure))) := by
  classical
  let r:=mixedIndices s
  let q:=mixedIndexFreq n
  let f:=mixedIndexSource n j
  have S (a:MixedIndex ι) (A:a∈r):MixedOutputEndpoint (q a:ℝ) (f a):=by
    rcases a with ⟨k,i,m,b⟩
    have E:k∈s ∧ i∈s ∧ m∈s ∧ b∈(Finset.univ:Finset (Fin 4)):=by
      simpa only [r,mixedIndices,Finset.product_eq_sprod,Finset.mem_product] using A
    exact mixed_band_endpoint (n i) (n m) (n k) (N i E.2.1) (N m E.2.2.1) (N k E.1)
      (J i E.2.1) (J m E.2.2.1) (J k E.1) b
  have M (a:MixedIndex ι) (A:a∈r):Measurable (f a):=by
    rcases a with ⟨k,i,m,b⟩
    have E:k∈s ∧ i∈s ∧ m∈s ∧ b∈(Finset.univ:Finset (Fin 4)):=by
      simpa only [r,mixedIndices,Finset.product_eq_sprod,Finset.mem_product] using A
    exact mixed_band_source_measured (n i) (n m) (n k) (J i E.2.1) (J m E.2.2.1) (J k E.1) b
  let u:MixedIndex ι→ℝ→ℝ:=fun a=>if A:a∈r then Classical.choose (mixed_physical_mode_response_exists (S a A) (M a A)) else fun _=>0
  have U (a:MixedIndex ι) (A:a∈r):MixedPhysicalModeResponse (q a) (f a) (u a):=by
    unfold u;rw [dif_pos A];exact Classical.choose_spec (mixed_physical_mode_response_exists (S a A) (M a A))
  let g:=finiteGraph r (fun a=>(q a:ℝ)) (fun a x=> -u a x)
  let h:=actualFiniteLeading s n j
  let force:=finiteAffineForce s n j
  have H:=actual_finite_leading_physical_graph s n j N J
  have G:PhysicalFiniteGraph g:=finite_physical_graph r q (fun a x=> -f a x) (fun a x=> -u a x)
    (fun a A=>mixed_physical_neg (U a A))
  have E (t:ℝ) (T:t∈Ioo (0:ℝ) 1) (φ:ℝ):jacobiPDE g t φ+cubicGraphEuler h t φ=0:=by
    have P:=finite_response_jacobi r q (fun a x=> -f a x) (fun a x=> -u a x)
      (fun a A=>finite_response_neg (U a A).equation) T φ
    change jacobiPDE g t φ=∑a∈r, -(f a t)*cos ((q a:ℝ)*φ) at P
    have Q:=actual_finite_mixed_source_decomposition s n j N J T φ
    change cubicGraphEuler h t φ=∑a∈r,f a t*cos ((q a:ℝ)*φ) at Q
    rw [P,Q];simp_rw [neg_mul,Finset.sum_neg_distrib];ring
  have R (t:ℝ) (T:t∈Ioo (0:ℝ) 1) (φ:ℝ):Tendsto (fun eps:ℝ=>
        (nonlinearGraphEuler (correctedGraph h g eps) t φ-eps*jacobiPDE h t φ)/eps^3) (𝓝[≠] (0:ℝ)) (𝓝 0):=
    physical_corrected_QES_residual H.jets G.jets T φ _ rfl (by linarith only [E t T φ])
  have F (eps : ℝ) (P:0<eps):Tendsto (finiteGraphPhysicalEntropy force h g eps)
      (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+finiteGraphShapeEntropy force h g eps)):=
    actual_finite_graph_physical_entropy force H G P
  have W3:=actual_finite_weak_cancellation s r n q j (fun a x=> -f a x) (fun a x=> -u a x) N J
    (fun a A=>mixed_physical_neg (U a A))
  have W0:=actual_finite_leading_stationary s n j N J
  have Q:=finite_leading_measured_quartic s n j N J
  have L:=actual_stationary_source_shape_entropy H.measuredR H.measuredA G.measuredR G.measuredA
    H.finiteQuad G.finiteQuad Q (affineSourceValue force h) (affineSourceValue force g) W3 W0
  exact ⟨g,G,E,R,F,L⟩

#print axioms actual_finite_leading_stationary
#print axioms actual_finite_optimized_cubic_entropy
end AdS4CFT3.DiskQES.Angular
