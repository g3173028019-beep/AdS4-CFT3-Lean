import AdS4CFT3.D4FluxActualBargmannTraceCollisionPackets

/-! # Actual Gaussian Gram as an exact all-finite-rank polynomial

The rank-independent collision packet lists and the exact
distinct-color contraction diagonal in packet length yield
a genuine polynomial in N for every multitrace matrix element
of the independent Gaussian diagonal model. Its basis is
falling factorials (N)_ell. All coefficients are finite sums
of genuine label-permutation counts times row factorials,
and no generic eigenvalue or large-N approximation is used.
This is the finite-rank oscillator model, not a claimed exact
interacting ABJM two-point function. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannAllRankTraceGram
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualMultiflavorResidualRing (trace)
open D4FluxActualUniversalTraceCollisionRelations (Letter)
open D4FluxActualBargmannTraceCollisionPackets (Packet packetPoly packets actual_packets)
open D4FluxActualBargmannDistinctPacketGram (exact_packet_gram different_length_gram matchingCount packet)
open D4FluxActualBargmannTraceWordContractions (rowFact)
open D4FluxActualBargmannPolynomialGram (gram)
open D4FluxActualBargmannGramLinearity (gram_add_left gram_add_right)
open Polynomial
variable {k m n:ℕ}
def fallingPoly (l:ℕ):ℂ[X]:=∏j∈Finset.range l,(X-C (j:ℂ))
theorem eval_fallingPoly (N l:ℕ):(fallingPoly l).eval (N:ℂ)=(N.descFactorial l:ℂ):=by
  induction l with
  | zero=>simp [fallingPoly]
  | succ l IH=>
    rw [fallingPoly,Finset.prod_range_succ,eval_mul,←fallingPoly,IH,eval_sub,eval_X,eval_C,
      Nat.descFactorial_succ,Nat.cast_mul]
    by_cases H:l≤N
    · rw [Nat.cast_sub H,mul_comm]
    · have J:N.descFactorial l=0:=Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [J]
def packetGramPoly (p q:Packet k):ℂ[X]:=
  if h:p.1=q.1 then fallingPoly p.1*
    C ((matchingCount p.2 (fun i=>q.2 (Fin.cast h i)):ℂ)*
      ∏j:Fin p.1,(rowFact (p.2 j).val:ℂ))
  else 0
theorem actual_packet_poly (N:ℕ) (p q:Packet k):
    (packetGramPoly p q).eval (N:ℂ)=gram (packetPoly N p) (packetPoly N q):=by
  obtain ⟨l,v⟩:=p
  obtain ⟨s,w⟩:=q
  by_cases H:l=s
  · subst s
    unfold packetGramPoly packetPoly
    simp only [dif_pos rfl,dif_pos True.intro,Fin.cast_eq_self,eval_mul,eval_C,eval_fallingPoly]
    rw [exact_packet_gram]
    ring
  · unfold packetGramPoly packetPoly
    rw [dif_neg H,eval_zero,different_length_gram v w H]
theorem gram_zero_left (F:Polys n):gram 0 F=0:=by
  unfold gram D4FluxActualBargmannPolynomialGram.evalPair
  simp
theorem gram_zero_right (F:Polys n):gram F 0=0:=by
  unfold gram D4FluxActualBargmannPolynomialGram.evalPair
  simp
theorem gram_list_left {ι:Type*} (L:List ι) (F:ι→Polys n) (G:Polys n):
    gram ((L.map F).sum) G=(L.map (fun i=>gram (F i) G)).sum:=by
  induction L with
  | nil=>simp [gram_zero_left]
  | cons a L IH=>simp only [List.map_cons,List.sum_cons,gram_add_left,IH]
theorem gram_list_right {ι:Type*} (L:List ι) (F:Polys n) (G:ι→Polys n):
    gram F ((L.map G).sum)=(L.map (fun i=>gram F (G i))).sum:=by
  induction L with
  | nil=>simp [gram_zero_right]
  | cons a L IH=>simp only [List.map_cons,List.sum_cons,gram_add_right,IH]
theorem eval_list {ι:Type*} (L:List ι) (F:ι→ℂ[X]) (a:ℂ):
    ((L.map F).sum).eval a=(L.map (fun j=>(F j).eval a)).sum:=by
  induction L with
  | nil=>simp
  | cons i L IH=>simp only [List.map_cons,List.sum_cons,eval_add,IH]
def traceGramPoly (v:Fin m→Letter k) (w:Fin n→Letter k):ℂ[X]:=
  ((packets m v).map (fun p=>((packets n w).map (packetGramPoly p)).sum)).sum
theorem all_rank_trace_gram (N:ℕ) (v:Fin m→Letter k) (w:Fin n→Letter k):
    (traceGramPoly v w).eval (N:ℂ)=gram (N:=N) (∏j:Fin m,trace (v j).val) (∏j:Fin n,trace (w j).val):=by
  rw [traceGramPoly,eval_list,actual_packets N m v,actual_packets N n w,gram_list_left]
  simp_rw [eval_list,actual_packet_poly,gram_list_right]
end AdS4CFT3.D4FluxActualBargmannAllRankTraceGram
#print axioms AdS4CFT3.D4FluxActualBargmannAllRankTraceGram.all_rank_trace_gram
