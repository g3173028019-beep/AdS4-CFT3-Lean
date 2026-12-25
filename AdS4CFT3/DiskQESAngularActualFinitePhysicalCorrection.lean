import AdS4CFT3.DiskQESAngularActualMixedBandAssembly
import AdS4CFT3.DiskQESAngularFinitePhysicalGraph

/-!
# Actual finite mixed-mode correction with physical measured graph data

All actual mixed source bands from the leading ordinary harmonic
superposition are globally measurable, including their total
derivative terms. Dispatch each band into its true output Green
kernel with finite measured energy and physical UV cubic trace.
Their finite sum (with the correcting negative sign) is a
genuine physical graph whose exact Jacobi operator cancels the
actual mixed cubic Euler source. The leading and correction
graphs both carry the full finite-area measure contracts.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
variable {ι : Type*}

theorem actual_mixed_sources_measurable (n m k : ℝ) {j l h : ℝ→ℝ}
    (J : InteriorSource j) (L : InteriorSource l) (H : InteriorSource h):
    Measurable (actualMixedMax n m k j l h) ∧
      Measurable (actualMixedMinus n m k j l h) ∧
      Measurable (actualMixedAltPlus n m k j l h) ∧
      Measurable (actualMixedAltMinus n m k j l h) := by
  have A:=measurable_weighted_response n J.continuous.measurable
  have B:=measurable_weighted_slope n J.continuous.measurable
  have C:=measurable_weighted_response m L.continuous.measurable
  have D:=measurable_weighted_slope m L.continuous.measurable
  have E:=measurable_weighted_response k H.continuous.measurable
  have G:Measurable ang:=by unfold ang;fun_prop
  have W:Measurable angularWeight:=by unfold angularWeight ang;fun_prop
  have P:Measurable (mixedPairSum n m (response n j) (responseSlope n j) (response m l) (responseSlope m l)):=by
    unfold mixedPairSum
    exact ((G.mul B).mul D).sub (((A.const_mul (n*m)).mul C).div G)
  have Q:Measurable (mixedPairDifference n m (response n j) (responseSlope n j) (response m l) (responseSlope m l)):=by
    unfold mixedPairDifference
    exact ((G.mul B).mul D).add (((A.const_mul (n*m)).mul C).div G)
  have AM:Measurable (mixedMaxAngular n m k (response n j) (responseSlope n j)
      (response m l) (responseSlope m l) (response k h) (responseSlope k h)):=by
    unfold mixedMaxAngular
    exact (((W.const_mul k).mul E).mul P).div_const 8
  have AD:Measurable (mixedAltAngular n m k (response n j) (responseSlope n j)
      (response m l) (responseSlope m l) (response k h) (responseSlope k h)):=by
    unfold mixedAltAngular
    exact (((W.const_mul k).mul E).mul Q).div_const 8
  have RM:=measurable_deriv (mixedMaxRadial n m k (response n j) (responseSlope n j)
      (response m l) (responseSlope m l) (response k h) (responseSlope k h))
  have RD:=measurable_deriv (mixedAltRadial n m k (response n j) (responseSlope n j)
      (response m l) (responseSlope m l) (response k h) (responseSlope k h))
  exact ⟨RM.add (AM.const_mul (n+m+k)),RM.sub (AM.const_mul (n+m-k)),
    RD.add (AD.const_mul (n-m+k)),RD.sub (AD.const_mul (n-m-k))⟩

theorem mixed_band_source_measured (n m k : ℝ) {j l h : ℝ→ℝ} (J : InteriorSource j)
    (L : InteriorSource l) (H : InteriorSource h) (b : Fin 4):
    Measurable (mixedBandSource n m k j l h b) := by
  obtain ⟨A,B,C,D⟩:=actual_mixed_sources_measurable n m k J L H
  fin_cases b <;>simp only [mixedBandSource,Fin.reduceEq,dif_pos,if_true,if_false] <;>assumption

theorem actual_finite_leading_physical_graph (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,2≤n i) (J : ∀i∈s,InteriorSource (j i)):
    PhysicalFiniteGraph (actualFiniteLeading s n j) := by
  apply finite_physical_graph s n j (fun i=>response (n i) (j i))
  intro i I
  have P:1<n i:=by have H:=N i I;omega
  have Q:1<(n i:ℝ):=by exact_mod_cast P
  have M:MixedModeResponse (n i) (j i) (response (n i) (j i)):=by
    refine ⟨response_radial_C2 Q (J i I),?_⟩
    intro t T;exact response_equation Q (J i I) T
  exact ⟨M,response_continuous_closed Q (J i I),response_measurable (n i) (J i I),
    response_uniform_cubic_bound Q (J i I),(response_measured_quad_quartic Q (J i I)).1⟩

theorem finite_physical_corrected_QES_of_sources (s : Finset ι) (q : ι→ℕ) (f : ι→ℝ→ℝ)
    (S : ∀i∈s,MixedOutputEndpoint (q i:ℝ) (f i)) (MF : ∀i∈s,Measurable (f i))
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (C : ∀t∈Ioo (0:ℝ) 1,∀φ,cubicGraphEuler h t φ=∑i∈s,f i t*cos ((q i:ℝ)*φ)):
    ∃g : ℝ→ℝ→ℝ,PhysicalFiniteGraph g ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,jacobiPDE g t φ+cubicGraphEuler h t φ=0) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,Tendsto (fun eps:ℝ=>
        (nonlinearGraphEuler (correctedGraph h g eps) t φ-eps*jacobiPDE h t φ)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 0)) := by
  classical
  let u : ι→ℝ→ℝ:=fun i=>if I:i∈s then Classical.choose (mixed_physical_mode_response_exists (S i I) (MF i I)) else fun _=>0
  have U (i : ι) (I : i∈s):MixedPhysicalModeResponse (q i) (f i) (u i):=by
    unfold u;rw [dif_pos I];exact Classical.choose_spec (mixed_physical_mode_response_exists (S i I) (MF i I))
  let g:=finiteGraph s (fun i=>(q i:ℝ)) (fun i x=> -u i x)
  have G:PhysicalFiniteGraph g:=finite_physical_graph s q (fun i x=> -f i x) (fun i x=> -u i x)
    (fun i I=>mixed_physical_neg (U i I))
  have P (t:ℝ) (T:t∈Ioo (0:ℝ) 1) (φ:ℝ):jacobiPDE g t φ+cubicGraphEuler h t φ=0:=by
    have E:=finite_response_jacobi s q (fun i x=> -f i x) (fun i x=> -u i x)
      (fun i I=>finite_response_neg (U i I).equation) T φ
    change jacobiPDE g t φ=∑i∈s, -(f i t)*cos ((q i:ℝ)*φ) at E
    rw [E,C t T φ]
    simp_rw [neg_mul,Finset.sum_neg_distrib];ring
  refine ⟨g,G,fun t T φ=>P t T φ,?_⟩
  intro t T φ
  exact physical_corrected_QES_residual H.jets G.jets T φ _ rfl (by linarith only [P t T φ])

theorem actual_finite_generated_physical_QES (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,2≤n i) (J : ∀i∈s,InteriorSource (j i)):
    ∃g:ℝ→ℝ→ℝ,PhysicalFiniteGraph g ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,jacobiPDE g t φ+cubicGraphEuler (actualFiniteLeading s n j) t φ=0) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,Tendsto (fun eps:ℝ=>
        (nonlinearGraphEuler (correctedGraph (actualFiniteLeading s n j) g eps) t φ-
          eps*jacobiPDE (actualFiniteLeading s n j) t φ)/eps^3) (𝓝[≠] (0:ℝ)) (𝓝 0)) := by
  apply finite_physical_corrected_QES_of_sources (mixedIndices s) (mixedIndexFreq n) (mixedIndexSource n j)
  · intro a A
    rcases a with ⟨k,i,m,b⟩
    have E:k∈s ∧ i∈s ∧ m∈s ∧ b∈(Finset.univ:Finset (Fin 4)):=by
      simpa only [mixedIndices,Finset.product_eq_sprod,Finset.mem_product] using A
    exact mixed_band_endpoint (n i) (n m) (n k) (N i E.2.1) (N m E.2.2.1) (N k E.1)
      (J i E.2.1) (J m E.2.2.1) (J k E.1) b
  · intro a A
    rcases a with ⟨k,i,m,b⟩
    have E:k∈s ∧ i∈s ∧ m∈s ∧ b∈(Finset.univ:Finset (Fin 4)):=by
      simpa only [mixedIndices,Finset.product_eq_sprod,Finset.mem_product] using A
    exact mixed_band_source_measured (n i) (n m) (n k) (J i E.2.1) (J m E.2.2.1) (J k E.1) b
  · exact actual_finite_leading_physical_graph s n j N J
  · intro t T φ;exact actual_finite_mixed_source_decomposition s n j N J T φ

#print axioms actual_finite_generated_physical_QES
end AdS4CFT3.DiskQES.Angular
