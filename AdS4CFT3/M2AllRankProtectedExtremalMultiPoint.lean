import AdS4CFT3.M2AllRankProtectedExtremalThreePoint
/-!
# All ordered extremal multi-point localized trace correlations

Permit any finite number of independently ordered stations, with an
initial contiguous block of same-null and a terminal block of
opposite-null polarizations. Each station may carry any collection
of original closed trace cycles. Both groups of cycles collapse to
the precise measured two-site pairing: every surviving contraction
keeps its original direction and eigenvalue-dependent weight. This
is the actual higher-point extension of the three-point OPE, not an
assertion that arbitrary alternating polarizations commute.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankTraceGram
open Finset M2AllRankOrdered M2FIRankTwo.Ordered
variable {N r n:ℕ}

def nullBlockCollapse (cut:ℕ) (i:Fin r):Fin 2:=if i.val<cut then 0 else 1

def blockNullPolarizations (cut:ℕ):Fin r→Spinor:=nullPolarizations ∘ nullBlockCollapse cut

lemma null_block_kernel (x:Fin N→ℝ) (cut:ℕ) (i j:Fin r) (a b:Fin N):
    kernel x (blockNullPolarizations cut) i j a b=
      kernel x nullPolarizations (nullBlockCollapse cut i) (nullBlockCollapse cut j) a b:=by
  by_cases I:i.val<cut <;> by_cases J:j.val<cut
  · have E:blockNullPolarizations cut i=nullPolarizations 0:=by simp [blockNullPolarizations,nullBlockCollapse,I]
    have F:blockNullPolarizations cut j=nullPolarizations 0:=by simp [blockNullPolarizations,nullBlockCollapse,J]
    unfold kernel
    rw [E,F,show nullBlockCollapse cut i=0 by simp [nullBlockCollapse,I],
      show nullBlockCollapse cut j=0 by simp [nullBlockCollapse,J]]
    simp [flavor,mul_comm]
  · have H:i < j:=by change i.val < j.val; omega
    simp only [kernel,H,ite_eq_left,nullBlockCollapse,I,J,ite_false,
      blockNullPolarizations,Function.comp_apply]
    norm_num
  · have H:j < i:=by change j.val < i.val; omega
    simp only [kernel,not_lt_of_ge H.le,H,ite_eq_left,nullBlockCollapse,I,J,
      ite_false,blockNullPolarizations,Function.comp_apply]
    norm_num
  · have E:blockNullPolarizations cut i=nullPolarizations 1:=by simp [blockNullPolarizations,nullBlockCollapse,I]
    have F:blockNullPolarizations cut j=nullPolarizations 1:=by simp [blockNullPolarizations,nullBlockCollapse,J]
    unfold kernel
    rw [E,F,show nullBlockCollapse cut i=1 by simp [nullBlockCollapse,I],
      show nullBlockCollapse cut j=1 by simp [nullBlockCollapse,J]]
    simp [flavor,mul_comm]

theorem actual_multisite_extremal_wick (x:Fin N→ℝ) (cut:ℕ)
    (s t:TraceType n) (S:TraceNetwork r (n+n))
    (L:S.loop=(nullTraceNetwork s t).loop)
    (P:∀i,nullBlockCollapse cut (S.site i)=(nullTraceNetwork s t).site i):
    fullOrdered x S (blockNullPolarizations cut)=
      fullOrdered x (nullTraceNetwork s t) nullPolarizations:=by
  unfold fullOrdered
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro u _
  have H:validColors S m u↔validColors (nullTraceNetwork s t) m u:=by
    unfold validColors
    rw [L]
  rw [propext H]
  split_ifs
  · unfold topologicalGraph
    apply prod_congr rfl
    intro i _
    rw [null_block_kernel,P,P,L]
  · rfl

def generalNullTag (left right:Fin n→Fin r):NullSlots n→Fin r
  | Sum.inl i=>left i
  | Sum.inr i=>right i

def generalNullNetwork (s t:TraceType n) (left right:Fin n→Fin r)
    (L:∀i,left (s i)=left i) (R:∀i,right (t i)=right i):TraceNetwork r (n+n):=
  ⟨generalNullTag left right ∘ (slotsEquiv n).symm,(nullTraceNetwork s t).loop,by
    intro i
    obtain ⟨j,rfl⟩:∃j,slotsEquiv n j=i:=⟨(slotsEquiv n).symm i,by simp⟩
    cases j with
    | inl j=>simpa [nullTraceNetwork,nullPerm,generalNullTag] using L j
    | inr j=>simpa [nullTraceNetwork,nullPerm,generalNullTag] using (R (t.symm j)).symm⟩

theorem actual_extremal_all_sites (cut:ℕ) (s t:TraceType n)
    (left right:Fin n→Fin r) (L:∀i,left (s i)=left i) (R:∀i,right (t i)=right i)
    (A:∀i,(left i).val<cut) (B:∀i,cut≤(right i).val) (φ:Fin r→ℝ):
    normalized 0 (fun x:Fin N→ℝ=>fullCharged x φ
      (generalNullNetwork s t left right L R) (blockNullPolarizations cut))=
        actualProtectedPair (N:=N) s t:=by
  have P:∀i,nullBlockCollapse cut ((generalNullNetwork s t left right L R).site i)=
      (nullTraceNetwork s t).site i:=by
    intro i
    obtain ⟨j,rfl⟩:∃j,slotsEquiv n j=i:=⟨(slotsEquiv n).symm i,by simp⟩
    cases j with
    | inl j=>simp [generalNullNetwork,nullTraceNetwork,nullSite,generalNullTag,nullBlockCollapse,A]
    | inr j=>simp [generalNullNetwork,nullTraceNetwork,nullSite,generalNullTag,nullBlockCollapse,
        not_lt_of_ge (B j)]
  unfold actualProtectedPair
  simp_rw [all_closed_transport_drops]
  apply congrArg (normalized (N:=N) 0)
  funext x
  exact actual_multisite_extremal_wick x cut s t _ rfl P

end AdS4CFT3.M2AllRankTraceGram
