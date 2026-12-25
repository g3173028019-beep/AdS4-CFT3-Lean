import AdS4CFT3.D4FluxActualUniversalTraceCollisionRelations
import AdS4CFT3.D4FluxActualProtectedAngularOperatorProduct
import AdS4CFT3.D4FluxActualHolomorphicHaarFusion

/-! # Actual classical trace insertion and compact angular collision mode

The genuine invariant classical trace product with a
distinct-color packet has the exact disjoint-color insertion
plus one collision term for each already occupied row. In
each collision the actual merged row label is the sum of its
four occupations. It maps to the product of the two genuine
holomorphic harmonics, a literal harmonic again, and the
actual normalized compact angular overlap is exactly the
positive extremal coefficient selecting that label.
The light dimension and continuous Hopf charge add.
This is a correspondence of classical operator multiplication
and true compact angular mode products, not a dynamical
holographic vertex or a claim of singleton interactions. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualProtectedAngularCollisionRule
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualUniversalTraceCollisionRelations (Letter plus merged merged_val)
open D4FluxActualMultiflavorDistinctTraces (distinctRows actual_recurrence)
open D4FluxActualMultiflavorResidualRing (trace weight)
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualIndependentComplexPhaseWeights (mode mode_add)
open D4FluxActualHolomorphicModesHarmonic (genuine_scalar_harmonic)
open D4FluxActualHolomorphicModeLensSelection (actual_scalar_lens_mode propagating_light)
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep)
open D4FluxActualScalarWeakLensTower (actualWeak eigen)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxActualHolomorphicHaarFusion (normalMode normalized_probability_cubic amplitude amplitude_pos)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxKKTraceFluxScalarMixing (kinetic ms)
variable {k m:ℕ}
def exp (r:Letter k):Ex:=Finsupp.equivFunOnFinite.symm r.val
theorem exp_degree (r:Letter k):(exp r).degree=weight r.val:=by
  rw [Finsupp.degree_eq_sum,weight];rfl
theorem exp_plus (r s:Letter k):exp (plus r s)=exp r+exp s:=by ext a;rfl
theorem merged_at (r:Letter k) (v:Fin m→Letter k) (j:Fin m):
    exp (merged r v j j)=exp r+exp (v j):=by
  rw [merged,if_pos rfl,exp_plus]
def distinctPacket (N:ℕ) (v:Fin m→Letter k):Polys N:=distinctRows (fun i=>(v i).val)
theorem actual_insertion (N:ℕ) (r:Letter k) (v:Fin m→Letter k):
    trace r.val*distinctPacket N v=
      distinctPacket N (Fin.cons r v)+∑j:Fin m,distinctPacket N (merged r v j):=by
  have V:(fun i=>(Fin.cons (α:=fun _=>Letter k) r v i).val)=Fin.cons r.val (fun i=>(v i).val):=by
    funext i;cases i using Fin.cases <;>rfl
  unfold distinctPacket
  rw [V]
  simp_rw [merged_val]
  exact actual_recurrence r.val (fun i=>(v i).val)
theorem actual_collision_mode (r:Letter k) (v:Fin m→Letter k) (j:Fin m):
    mode true (exp (merged r v j j))=mode true (exp r)*mode true (exp (v j)):=by
  rw [merged_at,mode_add]
theorem actual_merged_light_mode (hk:0<k) (r s:Letter k):
    scalarHarmonic (weight (plus r s).val) (mode true (exp r)*mode true (exp s)) ∧
      actualWeak k 0 (eigen (weight (plus r s).val))
        (scalarRep (mode true (exp r)*mode true (exp s))) ∧ 0 < kinetic (weight (plus r s).val):=by
  rw [←mode_add,←exp_plus]
  have H:2≤weight (plus r s).val:=by
    rw [plus,D4FluxActualVeroneseBraneLetters.weight_add]
    have R:=r.property.2;have S:=s.property.2;omega
  constructor
  · simpa only [exp_degree] using genuine_scalar_harmonic true (exp (plus r s))
  · refine ⟨?_,?_⟩
    · simpa only [exp_degree] using actual_scalar_lens_mode hk (exp (plus r s)) (by rw [exp_degree];exact (plus r s).property.1)
    · have E:2≤(exp (plus r s)).degree:=by rwa [exp_degree]
      simpa only [exp_degree] using (propagating_light (exp (plus r s))).1.mpr E
theorem actual_collision_overlap (r:Letter k) (v:Fin m→Letter k) (j:Fin m) (s:Letter k):
    pair (evalPoly (normalMode (exp s)))
      (evalPoly (normalMode (exp r)*normalMode (exp (v j))))/area=
      if s=merged r v j j then
      ((D4FluxActualHolomorphicHaarFusion.amplitude (exp s)/
      (D4FluxActualHolomorphicHaarFusion.amplitude (exp r)*
       D4FluxActualHolomorphicHaarFusion.amplitude (exp (v j))):ℝ):ℂ)
      else 0:=by
  rw [normalized_probability_cubic,←merged_at]
  have E:Function.Injective (exp (k:=k)):=by
    intro a b H
    apply Subtype.ext
    exact Finsupp.equivFunOnFinite.symm.injective H
  by_cases H:s=merged r v j j
  · simp [H]
  · rw [if_neg H,if_neg (fun J=>H (E J))]
end AdS4CFT3.D4FluxActualProtectedAngularCollisionRule
#print axioms AdS4CFT3.D4FluxActualProtectedAngularCollisionRule.actual_merged_light_mode
#print axioms AdS4CFT3.D4FluxActualProtectedAngularCollisionRule.actual_collision_overlap
