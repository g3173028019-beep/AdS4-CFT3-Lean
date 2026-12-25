import AdS4CFT3.DiskQESAngularFiniteResponseEquation

/-!
# Actual mixed source correction from a finite Fourier decomposition

Given a geometric leading graph with true interior C² jets and
its exact finite Fourier decomposition of the cubic Euler source,
each output is inverted by the correct normalized mode kernel.
The resulting finite graph uses the negative true responses,
has all interior geometric jets and cancels the exact cubic
Euler source. This is the integration step for complete mixed
finite-superposition source closure: no independent-mode
nonlinear approximation is made.
-/
noncomputable section
open Real Set Filter
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
variable {ι : Type*}
open Harmonic

theorem finite_corrected_QES_of_sources (s : Finset ι) (q : ι→ℕ) (f : ι→ℝ→ℝ)
    (S : ∀i∈s,MixedOutputEndpoint (q i:ℝ) (f i))
    {h : ℝ→ℝ→ℝ} (H : InteriorGraphJets h)
    (C : ∀t∈Ioo (0:ℝ) 1,∀φ,cubicGraphEuler h t φ=∑i∈s,f i t*cos ((q i:ℝ)*φ)):
    ∃g : ℝ→ℝ→ℝ,InteriorGraphJets g ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,jacobiPDE g t φ+cubicGraphEuler h t φ=0) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,Tendsto (fun eps:ℝ=>
        (nonlinearGraphEuler (correctedGraph h g eps) t φ-eps*jacobiPDE h t φ)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 0)) := by
  classical
  let u : ι→ℝ→ℝ:=fun i=>if I:i∈s then Classical.choose (mixed_mode_response_exists (S i I)) else fun _=>0
  have U (i : ι) (I : i∈s):MixedModeResponse (q i) (f i) (u i):=by
    unfold u;rw [dif_pos I];exact Classical.choose_spec (mixed_mode_response_exists (S i I))
  let g:=finiteGraph s (fun i=>(q i:ℝ)) (fun i x=> -u i x)
  have G:InteriorGraphJets g:=finite_graph_jets s (fun i=>(q i:ℝ)) (fun i x=> -u i x)
    (fun i I=>(finite_response_neg (U i I)).jets)
  have P (t:ℝ) (T:t∈Ioo (0:ℝ) 1) (φ:ℝ):jacobiPDE g t φ+cubicGraphEuler h t φ=0:=by
    have E:=finite_response_jacobi s q (fun i x=> -f i x) (fun i x=> -u i x)
      (fun i I=>finite_response_neg (U i I)) T φ
    change jacobiPDE g t φ=∑i∈s, -(f i t)*cos ((q i:ℝ)*φ) at E
    rw [E,C t T φ]
    simp_rw [neg_mul,Finset.sum_neg_distrib]
    ring
  refine ⟨g,G,fun t T φ=>P t T φ,?_⟩
  intro t T φ
  exact physical_corrected_QES_residual H G T φ _ rfl (by linarith only [P t T φ])

#print axioms finite_corrected_QES_of_sources
end AdS4CFT3.DiskQES.Angular
