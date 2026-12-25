import AdS4CFT3.D4FluxActualABJMChiralSignedRowSelection
import AdS4CFT3.D4FluxActualMultiflavorOrbitTraceGeneration

/-! # Actual signed chiral trace generation and neutral-row subalgebra

The true color distinct-assignment recurrence merges row
occupations by addition. It works for every row constraint
closed under addition, not merely unsigned degree divisibility.
In particular signed k-Gauss row trace letters generate the
entire genuine classical diagonal chiral invariant algebra.
The same argument applies to strictly rowwise-neutral
mesonic polynomials (no nonzero signed flux rows); net-neutral
mixed monopole states are not identified with this subalgebra.
No interacting quantum trace relation is assumed. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralSignedTraceGeneration
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorDressingImage (ActualExponent permuteSlots)
open D4FluxActualMultiflavorResidualRing (Row row trace WeylInvariant)
open D4FluxActualMultiflavorDistinctTraces
  (distinctRows mergedRows actual_recurrence distinct_empty)
open D4FluxActualMultiflavorOrbitTraceGeneration (actual_orbit_decomposition)
open D4FluxActualABJMChiralSignedRowSelection
  (signedWeight signed_add signed_physical_test trace_signed_physical chiralRing)
def rowTraces (N:ℕ) (P:Row→Prop):Subalgebra ℂ (Polys N):=
  Algebra.adjoin ℂ {f|∃r:Row,P r ∧ f=trace r}
theorem row_trace_mem {N:ℕ} {P:Row→Prop} (r:Row) (h:P r):trace (N:=N) r∈rowTraces N P:=
  Algebra.subset_adjoin ⟨r,h,rfl⟩
theorem distinct_mem_closed {N:ℕ} (P:Row→Prop)
    (add:∀r s,P r→P s→P (r+s)) (m:ℕ) (v:Fin m→Row) (h:∀i,P (v i)):
    distinctRows (N:=N) v∈rowTraces N P:=by
  induction m with
  | zero=>rw [distinct_empty];exact Subalgebra.one_mem _
  | succ m IH=>
    let r:=v 0
    let tail:Fin m→Row:=fun i=>v i.succ
    have E:Fin.cons r tail=v:=by funext i;cases i using Fin.cases <;>rfl
    have H:=actual_recurrence (N:=N) r tail
    rw [E] at H
    have A:trace r*distinctRows tail∈rowTraces N P:=
      Subalgebra.mul_mem _ (row_trace_mem r (h 0)) (IH tail (fun i=>h i.succ))
    have B:∑j:Fin m,distinctRows (mergedRows r tail j)∈rowTraces N P:=by
      apply Subalgebra.sum_mem
      intro j _
      apply IH
      intro i
      by_cases J:i=j
      · simp only [mergedRows,J,if_true]
        exact add r (tail j) (h 0) (h j.succ)
      · simpa [mergedRows,J] using h i.succ
    rw [←add_sub_cancel_right (distinctRows v) (∑j:Fin m,distinctRows (mergedRows r tail j)),←H]
    exact Subalgebra.sub_mem _ A B
theorem supported_weyl_mem_traces {N:ℕ} (P:Row→Prop) (add:∀r s,P r→P s→P (r+s))
    (F:Polys N) (h:∀d∈F.support,∀i:Fin N,P (row d i)) (hw:WeylInvariant F):
    F∈rowTraces N P:=by
  have E:(∑π:Equiv.Perm (Fin N),rename (permuteSlots π) F)=(N.factorial:ℂ) • F:=by
    unfold WeylInvariant at hw
    simp_rw [hw]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℂ N.factorial F).symm
  have H:(N.factorial:ℂ) • F∈rowTraces N P:=by
    rw [←E,actual_orbit_decomposition]
    apply (rowTraces N P).toSubmodule.sum_mem
    intro d hd
    apply (rowTraces N P).toSubmodule.smul_mem
    exact distinct_mem_closed P add N (row d) (h d hd)
  have Q:((N.factorial:ℂ)⁻¹) • ((N.factorial:ℂ) • F)∈rowTraces N P:=
    (rowTraces N P).toSubmodule.smul_mem _ H
  rwa [smul_smul,inv_mul_cancel₀ (by positivity : (N.factorial:ℂ)≠0),one_smul] at Q
def signedTraces (N k:ℕ):Subalgebra ℂ (Polys N):=rowTraces N (fun r=>(k:ℤ)∣signedWeight r)
theorem exact_signed_trace_ring (N k:ℕ) [NeZero k]:signedTraces N k=chiralRing N k:=by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro p ⟨r,h,rfl⟩
    exact trace_signed_physical r h
  · intro p hp
    obtain ⟨H,W⟩:=(signed_physical_test p).mp hp
    unfold signedTraces
    apply supported_weyl_mem_traces (fun r=>(k:ℤ)∣signedWeight r) _ p (fun d hd i=>H d hd i) W
    intro r s R S
    rw [signed_add]
    exact dvd_add R S
def mesonicTraces (N:ℕ):Subalgebra ℂ (Polys N):=rowTraces N (fun r=>signedWeight r=0)
theorem actual_neutral_row_trace_generation {N:ℕ} (p:Polys N)
    (h:∀d∈p.support,∀i:Fin N,signedWeight (row d i)=0) (W:WeylInvariant p):
      p∈mesonicTraces N:=by
  apply supported_weyl_mem_traces _ _ p h W
  intro r s R S
  rw [signed_add,R,S,zero_add]
end AdS4CFT3.D4FluxActualABJMChiralSignedTraceGeneration
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedTraceGeneration.exact_signed_trace_ring
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedTraceGeneration.actual_neutral_row_trace_generation
