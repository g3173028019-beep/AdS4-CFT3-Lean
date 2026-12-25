import AdS4CFT3.DiskQESAngularPositiveBandEndpoints
import AdS4CFT3.DiskQESAngularActualFinitePhysicalCorrection

/-!
# Actual finite mixed physical QES with arbitrary positive incoming modes

The actual leading graph may now include exceptional incoming
dipoles. Their true regular axis and UV jets yield the same full
ordered-triple physical Fourier source decomposition, with the
necessary additional lower-band resonance cancellation. Every
band receives the appropriate q=0/1/≥2 physical response and
measurable finite-energy cutoff trace. The actual finite
correcting graph therefore cancels the true cubic nonlinear
Euler residual, with no artificially constrained input mode
family beyond positive integer modes.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
variable {ι : Type*}

theorem positive_band_sum (n m k : ℕ) (u v z : ℝ→ℝ) (t φ : ℝ):
    (∑b:Fin 4,positiveBandSource n m k u v z b t*cos ((mixedBandFreq n m k b:ℝ)*φ))=
      positiveMaxSource n m k u v z t*cos (((n:ℝ)+m+k)*φ)+
      positiveMinusSource n m k u v z t*cos (((n:ℝ)+m-k)*φ)+
      positiveAltPlusSource n m k u v z t*cos (((n:ℝ)-m+k)*φ)+
      positiveAltMinusSource n m k u v z t*cos (((n:ℝ)-m-k)*φ) := by
  simp_rw [mixedBandFreq,signed_frequency_cosine]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  norm_num [mixedBandInt,positiveBandSource]
  ring

theorem positive_signed_source_measurable (n m σ β : ℝ) {u v z : ℝ→ℝ}
    (U : Measurable u) (V : Measurable v) (Z : Measurable z):
    Measurable (positiveSignedSource n m σ β u v z) := by
  have A:=measurable_deriv u
  have B:=measurable_deriv v
  have C:Measurable ang:=by unfold ang;fun_prop
  have W:Measurable angularWeight:=by unfold angularWeight ang;fun_prop
  have P:Measurable (positivePair n m σ u v):=by
    unfold positivePair
    exact ((C.mul A).mul B).add (((U.const_mul (σ*n*m)).mul V).div C)
  have D:=measurable_deriv (fun x=> -(radialWeight x*deriv z x)*positivePair n m σ u v x/8)
  unfold positiveSignedSource
  exact D.add ((((W.const_mul β).mul Z).mul P).div_const 8)

theorem positive_band_source_measurable (n m k : ℕ) {u v z : ℝ→ℝ}
    (U : Measurable u) (V : Measurable v) (Z : Measurable z) (b : Fin 4):
    Measurable (positiveBandSource n m k u v z b) := by
  fin_cases b
  · simp [positiveBandSource]
    rw [positive_mixed_max_source_eq];exact positive_signed_source_measurable _ _ _ _ U V Z
  · simp [positiveBandSource]
    rw [positive_mixed_minus_source_eq];exact positive_signed_source_measurable _ _ _ _ U V Z
  · simp [positiveBandSource]
    rw [positive_mixed_alt_plus_source_eq];exact positive_signed_source_measurable _ _ _ _ U V Z
  · simp [positiveBandSource]
    rw [positive_mixed_alt_minus_source_eq];exact positive_signed_source_measurable _ _ _ _ U V Z

def positiveFiniteLeading (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ) :=
  finiteGraph s (fun i=>(n i:ℝ)) (fun i=>positiveLeadingResponse (n i) (j i))

def positiveMixedIndexSource (n : ι→ℕ) (j : ι→ℝ→ℝ) (a : MixedIndex ι) :=
  positiveBandSource (n a.2.1) (n a.2.2.1) (n a.1)
    (positiveLeadingResponse (n a.2.1) (j a.2.1))
    (positiveLeadingResponse (n a.2.2.1) (j a.2.2.1))
    (positiveLeadingResponse (n a.1) (j a.1)) a.2.2.2

theorem positive_finite_leading_physical_graph (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,0<n i) (J : ∀i∈s,InteriorSource (j i)):
    PhysicalFiniteGraph (positiveFiniteLeading s n j) := by
  apply finite_physical_graph s n j (fun i=>positiveLeadingResponse (n i) (j i))
  intro i I;exact (actual_positive_leading_mode (N i I) (J i I)).physical

theorem positive_finite_source_decomposition (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,0<n i) (J : ∀i∈s,InteriorSource (j i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    cubicGraphEuler (positiveFiniteLeading s n j) t φ=
      ∑a∈mixedIndices s,positiveMixedIndexSource n j a t*cos ((mixedIndexFreq n a:ℝ)*φ) := by
  have U:∀i∈s,radialC2 (positiveLeadingResponse (n i) (j i)):=
    fun i I=>(actual_positive_leading_mode (N i I) (J i I)).physical.equation.jets
  unfold positiveFiniteLeading
  rw [actual_finite_cubic_euler_sources s (fun i=>(n i:ℝ)) (fun i=>positiveLeadingResponse (n i) (j i)) U T φ]
  unfold finiteTripleEulerSources mixedIndices positiveMixedIndexSource mixedIndexFreq
  simp only [Finset.product_eq_sprod,Finset.sum_product]
  apply Finset.sum_congr rfl;intro k K
  apply Finset.sum_congr rfl;intro i I
  apply Finset.sum_congr rfl;intro m M
  rw [positive_band_sum]
  rfl

theorem actual_positive_finite_physical_QES (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,0<n i) (J : ∀i∈s,InteriorSource (j i)):
    ∃g:ℝ→ℝ→ℝ,PhysicalFiniteGraph g ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,jacobiPDE g t φ+cubicGraphEuler (positiveFiniteLeading s n j) t φ=0) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,Tendsto (fun eps:ℝ=>
        (nonlinearGraphEuler (correctedGraph (positiveFiniteLeading s n j) g eps) t φ-
          eps*jacobiPDE (positiveFiniteLeading s n j) t φ)/eps^3) (𝓝[≠] (0:ℝ)) (𝓝 0)) := by
  apply finite_physical_corrected_QES_of_sources (mixedIndices s) (mixedIndexFreq n) (positiveMixedIndexSource n j)
  · intro a A
    rcases a with ⟨k,i,m,b⟩
    have E:k∈s ∧ i∈s ∧ m∈s ∧ b∈(Finset.univ:Finset (Fin 4)):=by
      simpa only [mixedIndices,Finset.product_eq_sprod,Finset.mem_product] using A
    exact positive_band_endpoint (actual_positive_leading_mode (N i E.2.1) (J i E.2.1))
      (actual_positive_leading_mode (N m E.2.2.1) (J m E.2.2.1))
      (actual_positive_leading_mode (N k E.1) (J k E.1)) b
  · intro a A
    rcases a with ⟨k,i,m,b⟩
    have E:k∈s ∧ i∈s ∧ m∈s ∧ b∈(Finset.univ:Finset (Fin 4)):=by
      simpa only [mixedIndices,Finset.product_eq_sprod,Finset.mem_product] using A
    exact positive_band_source_measurable (n i) (n m) (n k)
      (actual_positive_leading_mode (N i E.2.1) (J i E.2.1)).physical.heightMeasured
      (actual_positive_leading_mode (N m E.2.2.1) (J m E.2.2.1)).physical.heightMeasured
      (actual_positive_leading_mode (N k E.1) (J k E.1)).physical.heightMeasured b
  · exact positive_finite_leading_physical_graph s n j N J
  · intro t T φ;exact positive_finite_source_decomposition s n j N J T φ

#print axioms positive_finite_source_decomposition
#print axioms actual_positive_finite_physical_QES
end AdS4CFT3.DiskQES.Angular
