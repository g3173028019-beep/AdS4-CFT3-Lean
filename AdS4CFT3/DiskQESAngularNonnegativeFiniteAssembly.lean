import AdS4CFT3.DiskQESAngularNonnegativeBandEndpoints

/-!
# Actual finite nonnegative incoming-mode physical cubic QES

All three physical kernel normalizations now appear both in the
incoming and outgoing graph. The actual finite cubic Euler
expansion is unchanged. Each true signed generated source is
admissible to its correct zero/dipole/ordinary inverse. Therefore
the complete genuine mixed spatial correcting graph has the
physical measured finite energy and uniform cubic UV trace,
and cancels the true nonlinear Euler residual through cubic order.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
variable {ι : Type*}

def nonnegativeFiniteLeading (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ) :=
  finiteGraph s (fun i=>(n i:ℝ)) (fun i=>nonnegativeLeadingResponse (n i) (j i))

def nonnegativeMixedIndexSource (n : ι→ℕ) (j : ι→ℝ→ℝ) (a : MixedIndex ι) :=
  positiveBandSource (n a.2.1) (n a.2.2.1) (n a.1)
    (nonnegativeLeadingResponse (n a.2.1) (j a.2.1))
    (nonnegativeLeadingResponse (n a.2.2.1) (j a.2.2.1))
    (nonnegativeLeadingResponse (n a.1) (j a.1)) a.2.2.2

theorem nonnegative_finite_leading_physical_graph (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)):
    PhysicalFiniteGraph (nonnegativeFiniteLeading s n j) := by
  apply finite_physical_graph s n j (fun i=>nonnegativeLeadingResponse (n i) (j i))
  intro i I;exact (actual_nonnegative_leading_mode (n i) (J i I)).physical

theorem nonnegative_finite_source_decomposition (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    cubicGraphEuler (nonnegativeFiniteLeading s n j) t φ=
      ∑a∈mixedIndices s,nonnegativeMixedIndexSource n j a t*cos ((mixedIndexFreq n a:ℝ)*φ) := by
  have U:∀i∈s,radialC2 (nonnegativeLeadingResponse (n i) (j i)):=
    fun i I=>(actual_nonnegative_leading_mode (n i) (J i I)).physical.equation.jets
  unfold nonnegativeFiniteLeading
  rw [actual_finite_cubic_euler_sources s (fun i=>(n i:ℝ)) (fun i=>nonnegativeLeadingResponse (n i) (j i)) U T φ]
  unfold finiteTripleEulerSources mixedIndices nonnegativeMixedIndexSource mixedIndexFreq
  simp only [Finset.product_eq_sprod,Finset.sum_product]
  apply Finset.sum_congr rfl;intro k K
  apply Finset.sum_congr rfl;intro i I
  apply Finset.sum_congr rfl;intro m M
  rw [positive_band_sum]
  rfl

theorem actual_nonnegative_finite_physical_QES (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)):
    ∃g:ℝ→ℝ→ℝ,PhysicalFiniteGraph g ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,jacobiPDE g t φ+cubicGraphEuler (nonnegativeFiniteLeading s n j) t φ=0) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,Tendsto (fun eps:ℝ=>
        (nonlinearGraphEuler (correctedGraph (nonnegativeFiniteLeading s n j) g eps) t φ-
          eps*jacobiPDE (nonnegativeFiniteLeading s n j) t φ)/eps^3) (𝓝[≠] (0:ℝ)) (𝓝 0)) := by
  apply finite_physical_corrected_QES_of_sources (mixedIndices s) (mixedIndexFreq n) (nonnegativeMixedIndexSource n j)
  · intro a A
    rcases a with ⟨k,i,m,b⟩
    have E:k∈s ∧ i∈s ∧ m∈s ∧ b∈(Finset.univ:Finset (Fin 4)):=by
      simpa only [mixedIndices,Finset.product_eq_sprod,Finset.mem_product] using A
    exact nonnegative_band_endpoint (actual_nonnegative_leading_mode (n i) (J i E.2.1))
      (actual_nonnegative_leading_mode (n m) (J m E.2.2.1))
      (actual_nonnegative_leading_mode (n k) (J k E.1)) b
  · intro a A
    rcases a with ⟨k,i,m,b⟩
    have E:k∈s ∧ i∈s ∧ m∈s ∧ b∈(Finset.univ:Finset (Fin 4)):=by
      simpa only [mixedIndices,Finset.product_eq_sprod,Finset.mem_product] using A
    exact positive_band_source_measurable (n i) (n m) (n k)
      (actual_nonnegative_leading_mode (n i) (J i E.2.1)).physical.heightMeasured
      (actual_nonnegative_leading_mode (n m) (J m E.2.2.1)).physical.heightMeasured
      (actual_nonnegative_leading_mode (n k) (J k E.1)).physical.heightMeasured b
  · exact nonnegative_finite_leading_physical_graph s n j J
  · intro t T φ;exact nonnegative_finite_source_decomposition s n j J T φ


#print axioms nonnegative_finite_source_decomposition
#print axioms actual_nonnegative_finite_physical_QES
end AdS4CFT3.DiskQES.Angular
