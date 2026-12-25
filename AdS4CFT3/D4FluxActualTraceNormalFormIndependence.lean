import AdS4CFT3.D4FluxActualTraceAssignmentLeadingRows

/-! # Independence of all finite-rank trace-normal monomials

A nonzero universal trace polynomial of trace number at most N
contains a term of maximal trace number m. Inject its m actual
row letters into m distinct physical colors. The resulting
Cartesian monomial occurs in its trace image with a strictly
positive integer coefficient. A contribution from any other
formal monomial of degree ≤m would have m occupied colors,
hence it must have m letters and an injective assignment.
Recovering the original formal word then forces equality of the
formal exponents. The selected actual coefficient cannot cancel.
This proves injectivity on the entire degree-≤N normal space,
even though the set of allowed positive row symbols is infinite.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTraceNormalFormIndependence
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualUniversalTraceCollisionRelations (Letter Formal traceMap)
open D4FluxActualTraceCollisionNormalForm (word monomial_word)
open D4FluxActualTraceAssignmentLeadingRows
variable {N k m:ℕ}
theorem trace_word_coeff (v:Fin m→Letter k) (d:ActualExponent N):
    (traceMap N k (word v)).coeff d=
      (((Finset.univ:Finset (Fin m→Fin N)).filter (fun f=>d=assignmentExponent v f)).card:ℂ):=by
  classical
  rw [trace_word_expansion,coeff_sum]
  simp only [coeff_monomial]
  rw [←Finset.sum_filter]
  simp
theorem trace_word_coeff_nonzero (v:Fin m→Letter k) (f:Fin m→Fin N):
    (traceMap N k (word v)).coeff (assignmentExponent v f)≠0:=by
  classical
  rw [trace_word_coeff]
  exact_mod_cast (Finset.card_ne_zero.mpr ⟨f,by simp⟩)
theorem nonzero_coeff_assignment (v:Fin m→Letter k) (d:ActualExponent N)
    (H:(traceMap N k (word v)).coeff d≠0):
    ∃f:Fin m→Fin N,assignmentExponent v f=d:=by
  classical
  rw [trace_word_coeff] at H
  have E:((Finset.univ:Finset (Fin m→Fin N)).filter (fun f=>d=assignmentExponent v f)).card≠0:=by
    exact_mod_cast H
  obtain ⟨f,hf⟩:=Finset.card_ne_zero.mp E
  have F:d=assignmentExponent v f:=(Finset.mem_filter.mp hf).2
  exact ⟨f,F.symm⟩
theorem no_cross_leading (e e':Letter k→₀ℕ) {v:Fin (e.sum (fun _ n=>n))→Letter k}
    (V:word v=monomial e 1) (f:Fin (e.sum (fun _ n=>n))→Fin N)
    (hf:Function.Injective f) (H:e'.sum (fun _ n=>n)≤e.sum (fun _ n=>n))
    (E:(traceMap N k (monomial e' 1)).coeff (assignmentExponent v f)≠0):
    e'=e:=by
  obtain ⟨w,W⟩:=monomial_word e'
  rw [←W] at E
  obtain ⟨g,G⟩:=nonzero_coeff_assignment w _ E
  have cardF: (occupied (assignmentExponent v f)).card=e.sum (fun _ n=>n):=
    (full_occupation_iff v f).mpr hf
  have H1:=occupied_card_le w g
  rw [G,cardF] at H1
  have hg:Function.Injective g:=(full_occupation_iff w g).mp (by rw [G,cardF];omega)
  have I:=recovered_on_injection v f hf
  have J:=recovered_on_injection w g hg
  rw [G,I,W,V] at J
  have K:monomial e 1=monomial e' (1:ℂ):=J
  by_contra! Z
  have C:=congrArg (fun p:Formal k=>p.coeff e) K
  rw [coeff_monomial,if_pos rfl,coeff_monomial,if_neg (Ne.symm Z)] at C
  exact one_ne_zero C
theorem coefficient_expand (F:Formal k) (d:ActualExponent N):
    (traceMap N k F).coeff d=
      ∑e∈F.support,F.coeff e*(traceMap N k (monomial e 1)).coeff d:=by
  calc
    _=(traceMap N k (∑e∈F.support,monomial e (F.coeff e))).coeff d:=by
      rw [F.support_sum_monomial_coeff]
    _=_:=by
      rw [map_sum,coeff_sum]
      apply Finset.sum_congr rfl;intro e _
      rw [show monomial e (F.coeff e)=C (F.coeff e)*monomial e 1 by rw [C_mul_monomial,mul_one],
        map_mul,show traceMap N k (C (F.coeff e))=C (F.coeff e) from aeval_C _ _,coeff_C_mul]
/-- The actual trace map is injective on the complete low-trace
    normal-form subspace, not only on mutually distinct row variables. -/
theorem low_degree_nonzero (F:Formal k) (H:F.totalDegree≤N) (Z:F≠0):
    traceMap N k F≠0:=by
  classical
  obtain ⟨e,he,hmax⟩:=F.support.exists_mem_eq_sup
    (by simpa [MvPolynomial.support_nonempty] using Z) (fun e=>e.sum (fun _ n=>n))
  have T:e.sum (fun _ n=>n)=F.totalDegree:=hmax.symm
  obtain ⟨v,V⟩:=monomial_word e
  let f:Fin (e.sum (fun _ n=>n))→Fin N:=Fin.castLE (T ▸ H)
  have hf:Function.Injective f:=Fin.castLE_injective _
  let d:=assignmentExponent v f
  have W:(traceMap N k F).coeff d=F.coeff e*(traceMap N k (monomial e 1)).coeff d:=by
    rw [coefficient_expand,Finset.sum_eq_single e]
    · intro e' he' E
      refine mul_eq_zero_of_right _ ?_
      by_contra! G
      have L:e'.sum (fun _ n=>n)≤e.sum (fun _ n=>n):=(le_totalDegree he').trans_eq T.symm
      exact E (no_cross_leading e e' V f hf L G)
    · intro E;exact (E he).elim
  have C:(traceMap N k (monomial e 1)).coeff d≠0:=by
    rw [←V]
    exact trace_word_coeff_nonzero v f
  intro h
  rw [h] at W
  simp only [MvPolynomial.coeff_zero] at W
  exact (mul_ne_zero (mem_support_iff.mp he) C) W.symm
end AdS4CFT3.D4FluxActualTraceNormalFormIndependence
#print axioms AdS4CFT3.D4FluxActualTraceNormalFormIndependence.low_degree_nonzero
