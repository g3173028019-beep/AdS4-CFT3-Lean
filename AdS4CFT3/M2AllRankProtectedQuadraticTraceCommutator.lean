import AdS4CFT3.M2AllRankProtectedQuadraticPolarizedPair
/-!
# The actual nonextremal quadratic trace commutator with a spectator

Exchange the first two independently placed real localized quadratic
traces at arbitrary complex polarizations p,q, retaining the third
quadratic spectator r. The complete original six-slot Wick integral
difference is exactly 4[p,q] times the genuine mixed quadratic
trace two-point function, defined as the polarization difference of
the original four-slot closed trace networks. This is a concrete
finite-N OPE contact into a smaller closed-trace observable, not
merely an elementary covariance jump or a free-center contact.
-/
noncomputable section
open scoped Classical
open Finset AdS4CFT3.M2FIRankTwo.Ordered
open AdS4CFT3.M2AllRankTraceGram
open AdS4CFT3.M2ActualDegreeTwoLocalizedGapWeight (twoCycle)
namespace AdS4CFT3.M2AllRankOrdered
variable {N:ℕ}

def actualQuadraticTriangle (ζ:ℝ) (p q r:Spinor) (φ:Fin 3→ℝ):ℂ:=
  normalized ζ (fun x:Fin N→ℝ=>fullCharged x φ quadraticTriangleNetwork ![p,q,r])

theorem actual_quadratic_triangle_readout (ζ:ℝ) (p q r:Spinor) (φ:Fin 3→ℝ):
    actualQuadraticTriangle (N:=N) ζ p q r φ=
      2*(flavor p q*flavor q r*flavor p r)*
        normalized ζ (fun x:Fin N→ℝ=>(quadraticWick x:ℂ)):=by
  unfold actualQuadraticTriangle
  rw [actual_full_charged_triangle]
  rfl

/-- Adjacent exchange of two quadratic trace insertions with an
independently polarized quadratic spectator. Both sides use the
original physical localized trace networks; the mixed operator is
the symmetrized polarization of the same quadratic insertion. -/
theorem actual_quadratic_trace_commutator (ζ:ℝ) (p q r:Spinor)
    (φ φ':Fin 3→ℝ) (ψ:Fin 2→ℝ):
    actualQuadraticTriangle (N:=N) ζ p q r φ-
      actualQuadraticTriangle (N:=N) ζ q p r φ'=
        4*flavor p q*actualMixedQuadraticPair (N:=N) ζ p q r ψ:=by
  simp only [actual_quadratic_triangle_readout,actual_mixed_quadratic_pair]
  have E:flavor q p= -flavor p q:=by unfold flavor; ring
  rw [E]
  ring

lemma actual_quadratic_norm_measured :
    normalized 0 (fun x:Fin N→ℝ=>(quadraticWick x:ℂ))=
      actualProtectedPair (N:=N) twoCycle twoCycle:=by
  unfold actualProtectedPair
  simp_rw [all_closed_transport_drops,actual_two_cycle_raw]

theorem actual_quadratic_norm_positive (h:0<N):
    0<(normalized 0 (fun x:Fin N→ℝ=>(quadraticWick x:ℂ))).re:=by
  rw [actual_quadratic_norm_measured,actual_localized_feature_pair,
    M2ActualDegreeTwoTraceSelfFeature.actual_two_slot_sewn_self,Complex.ofReal_re]
  apply mul_pos (by norm_num)
  apply sum_pos'
  · intro u _
    exact (averaged_edge_positive (edgeWord twoCycle u)).le
  · let u:M2AllRankTraceGram.Coloring N 2:=fun _=>⟨0,h⟩
    exact ⟨u,mem_univ _,averaged_edge_positive (edgeWord twoCycle u)⟩

/-- A concrete nonzero normalized order asymmetry at every nonempty
finite color rank, with a quadratic spectator. The difference is
already defined in terms of the genuine finite-N measured trace
subspace. It is not a conjectured infinite-rank commutator. -/
theorem actual_quadratic_trace_noncommutative (h:0<N)
    (φ φ':Fin 3→ℝ):
    actualQuadraticTriangle (N:=N) 0 (1,0) (0,1) (1,1) φ≠
      actualQuadraticTriangle (N:=N) 0 (0,1) (1,0) (1,1) φ':=by
  intro E
  have H:=actual_quadratic_trace_commutator (N:=N) 0 (1,0) (0,1) (1,1) φ φ'
    (fun _=>0)
  rw [E,sub_self,actual_mixed_quadratic_pair] at H
  norm_num [flavor] at H
  have P:=actual_quadratic_norm_positive (N:=N) h
  have Q:=congrArg Complex.re H
  norm_num at Q
  linarith

end AdS4CFT3.M2AllRankOrdered
#print axioms AdS4CFT3.M2AllRankOrdered.actual_quadratic_trace_commutator
#print axioms AdS4CFT3.M2AllRankOrdered.actual_quadratic_trace_noncommutative
