import AdS4CFT3.DiskQESAngularCubicWeakWork
import AdS4CFT3.DiskQESAngularPhaseResponseMatrix

/-!
# Actual Galerkin cubic correction from the full infinite geometry

The cubic weak source evaluated against actual physical
Green basis graphs determines a finite vector. Its inverse
Jacobi energy matrix gives a genuine finite-dimensional
correcting graph, with the physical source boundary
conditions and regularity preserved by the already proved
Green construction. The resulting graph cancels the full
infinite leading shape's cubic weak residual on the entire
chosen Galerkin basis, not merely on isolated harmonics.
-/
noncomputable section
open Real Set Filter MeasureTheory Matrix
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cubicGalerkinWorkVector (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (h : ℝ→ℝ→ℝ) (i : ι) :=
  cubicGraphWeakWork h (phaseResponseBasis n α j i)

def cubicGalerkinCoefficients (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (h : ℝ→ℝ→ℝ) :=
  (phaseResponseGram n α j)⁻¹ *ᵥ (fun i=> -cubicGalerkinWorkVector n α j h i)

def cubicGalerkinCorrection (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (h : ℝ→ℝ→ℝ) :=
  phaseScaledResponse n α j (cubicGalerkinCoefficients n α j h)

theorem cubic_galerkin_coefficients_exact (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (h : ℝ→ℝ→ℝ)
    (U : IsUnit (phaseResponseGram n α j).det):
    (phaseResponseGram n α j) *ᵥ cubicGalerkinCoefficients n α j h=fun i=> -cubicGalerkinWorkVector n α j h i := by
  unfold cubicGalerkinCoefficients
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ U,Matrix.one_mulVec]

theorem scaled_response_basis_pair (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (J : ∀i,InteriorSource (j i))
    (c : ι→ℝ) (i : ι):
    graphCrossValue (phaseResponseBasis n α j i) (phaseScaledResponse n α j c)= -((phaseResponseGram n α j) *ᵥ c) i := by
  have E:=phase_leading_cross_weak {i} n α j (fun k _=>J k) Finset.univ n α (fun k t=>c k*j k t)
    (fun k _=>interior_source_scale (J k) (c k))
  have A:phaseFiniteAffineForce {i} n α j=phaseTest (n i) (α i) (j i):=by
    funext x;unfold phaseFiniteAffineForce phaseTest;simp only [Finset.sum_singleton]
  rw [A] at E
  change graphCrossValue (phaseResponseBasis n α j i) (phaseScaledResponse n α j c)+
    phaseMomentVector n α j (phaseScaledResponse n α j c) i=0 at E
  rw [phase_scaled_response_moments n α j J c] at E
  linarith only [E]

theorem actual_cubic_galerkin_basis_weak (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (J : ∀i,InteriorSource (j i))
    (h : ℝ→ℝ→ℝ) (U : IsUnit (phaseResponseGram n α j).det) (i : ι):
    graphCrossValue (cubicGalerkinCorrection n α j h) (phaseResponseBasis n α j i)=
      cubicGraphWeakWork h (phaseResponseBasis n α j i) := by
  rw [graph_cross_symmetric,cubicGalerkinCorrection,scaled_response_basis_pair n α j J,
    cubic_galerkin_coefficients_exact n α j h U]
  change - -cubicGalerkinWorkVector n α j h i=_
  rw [neg_neg];rfl

theorem scaled_response_true_derivative_sums (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (J : ∀i,InteriorSource (j i))
    (c : ι→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial (phaseScaledResponse n α j c) t φ=∑i,c i*graphRadial (phaseResponseBasis n α j i) t φ ∧
    graphAngular (phaseScaledResponse n α j c) t φ=∑i,c i*graphAngular (phaseResponseBasis n α j i) t φ := by
  have U:∀i∈Finset.univ,radialC2 (nonnegativeLeadingResponse (n i) (fun t=>c i*j i t)):=fun i _=>
    (actual_nonnegative_leading_mode (n i) (interior_source_scale (J i) (c i))).physical.equation.jets
  unfold phaseScaledResponse phaseResponseBasis phaseFiniteLeading
  rw [phase_finite_graph_radial _ n α _ U T φ,phase_finite_graph_angular]
  constructor
  · apply Finset.sum_congr rfl;intro i I
    rw [phase_finite_graph_radial _ n α _ (fun k _=>(actual_nonnegative_leading_mode (n k) (J k)).physical.equation.jets) T φ,
      nonnegative_leading_response_source_scale,Finset.sum_singleton]
    unfold phaseModeR
    have D:=((actual_nonnegative_leading_mode (n i) (J i)).physical.equation.jets t T).1
    rw [D.hasDerivAt.const_mul (c i) |>.deriv];ring
  · apply Finset.sum_congr rfl;intro i I
    rw [phase_finite_graph_angular,nonnegative_leading_response_source_scale,Finset.sum_singleton]
    unfold phaseModeA;ring

theorem cubic_weak_work_scaled_response (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (J : ∀i,InteriorSource (j i))
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B) (c : ι→ℝ):
    cubicGraphWeakWork h (phaseScaledResponse n α j c)=dotProduct c (cubicGalerkinWorkVector n α j h) := by
  have I (i:ι):Integrable (cubicGraphWeakDensity h (phaseResponseBasis n α j i)) diskMeasure:=
    cubic_weak_work_integrable H (phase_response_basis_physical n α j J i) B0 D
  have E:(fun x=>cubicGraphWeakDensity h (phaseScaledResponse n α j c) x)=ᵐ[diskMeasure]
      fun x=>∑i,c i*cubicGraphWeakDensity h (phaseResponseBasis n α j i) x:=by
    filter_upwards [ae_actual_depth] with x X
    obtain ⟨R,A⟩:=scaled_response_true_derivative_sums n α j J c X x.2
    unfold cubicGraphWeakDensity fullCross measuredGraphR measuredGraphA crossDensity
    rw [R,A,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i I0;ring
  unfold cubicGraphWeakWork dotProduct cubicGalerkinWorkVector
  rw [integral_congr_ae E,integral_finsetSum Finset.univ (fun i _=>(I i).const_mul (c i))]
  simp_rw [integral_const_mul]
  rfl

theorem actual_cubic_galerkin_self_work (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (J : ∀i,InteriorSource (j i))
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (U : IsUnit (phaseResponseGram n α j).det):
    2*graphQuadValue (cubicGalerkinCorrection n α j h)=cubicGraphWeakWork h (cubicGalerkinCorrection n α j h) := by
  let c:=cubicGalerkinCoefficients n α j h
  have E:=phase_response_gram_negative n α j J c
  change dotProduct c ((phaseResponseGram n α j) *ᵥ cubicGalerkinCoefficients n α j h)=
    -2*graphQuadValue (cubicGalerkinCorrection n α j h) at E
  rw [cubic_galerkin_coefficients_exact n α j h U] at E
  have A:dotProduct c (fun i=> -cubicGalerkinWorkVector n α j h i)= -dotProduct c (cubicGalerkinWorkVector n α j h):=by
    unfold dotProduct;simp only [mul_neg,Finset.sum_neg_distrib]
  rw [A] at E
  have W:=cubic_weak_work_scaled_response n α j J H B0 D c
  change cubicGraphWeakWork h (cubicGalerkinCorrection n α j h)=dotProduct c (cubicGalerkinWorkVector n α j h) at W
  linarith only [E,W]

#print axioms actual_cubic_galerkin_basis_weak
#print axioms actual_cubic_galerkin_self_work
end AdS4CFT3.DiskQES.Angular
