import AdS4CFT3.DiskQESAngularPhaseFiniteEuler
import AdS4CFT3.DiskQESAngularFinitePhysicalEntropy

/-!
# Actual arbitrary-phase finite cubic physical QES correction

Every nonnegative incoming mode may carry an independent
angular phase. The leading radial, exceptional dipole and
ordinary Green responses produce the actual full mixed
signed-band sources. Their endpoint contract is phase
independent; the correcting physical graph uses the precise
signed phase assigned to each magnitude. Its true nonlinear
Euler residual cancels through cubic order, and its true
physical-z entropy exists at every fixed positive coupling.
This is the fixed affine spatial generalized entropy model.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

def phaseFiniteLeading (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) :=
  phaseFiniteGraph s n α (fun i=>nonnegativeLeadingResponse (n i) (j i))

def phaseFiniteAffineForce (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (x : ℝ×ℝ) :=
  ∑i∈s,j i x.1*cos ((n i:ℝ)*x.2+α i)

theorem phase_finite_leading_physical_graph (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)):
    PhysicalFiniteGraph (phaseFiniteLeading s n α j) := by
  apply phase_finite_physical_graph s n α j (fun i=>nonnegativeLeadingResponse (n i) (j i))
  intro i I;exact (actual_nonnegative_leading_mode (n i) (J i I)).physical

theorem phase_actual_finite_source_decomposition (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    cubicGraphEuler (phaseFiniteLeading s n α j) t φ=
      ∑a∈mixedIndices s,nonnegativeMixedIndexSource n j a t*
        cos ((mixedIndexFreq n a:ℝ)*φ+mixedIndexPhase n α a) := by
  exact phase_finite_cubic_euler_sources s n α (fun i=>nonnegativeLeadingResponse (n i) (j i))
    (fun i I=>(actual_nonnegative_leading_mode (n i) (J i I)).physical.equation.jets) T φ

theorem actual_phase_finite_physical_QES (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)):
    ∃g:ℝ→ℝ→ℝ,PhysicalFiniteGraph g ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,jacobiPDE g t φ+cubicGraphEuler (phaseFiniteLeading s n α j) t φ=0) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,Tendsto (fun eps:ℝ=>
        (nonlinearGraphEuler (correctedGraph (phaseFiniteLeading s n α j) g eps) t φ-
          eps*jacobiPDE (phaseFiniteLeading s n α j) t φ)/eps^3) (𝓝[≠] (0:ℝ)) (𝓝 0)) ∧
      (∀eps>0,Tendsto
        (finiteGraphPhysicalEntropy (phaseFiniteAffineForce s n α j) (phaseFiniteLeading s n α j) g eps)
        (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+finiteGraphShapeEntropy (phaseFiniteAffineForce s n α j) (phaseFiniteLeading s n α j) g eps))) := by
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
  exact ⟨g,G,E,R,F⟩

#print axioms phase_actual_finite_source_decomposition
#print axioms actual_phase_finite_physical_QES
end AdS4CFT3.DiskQES.Angular
