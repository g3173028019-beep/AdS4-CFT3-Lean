import AdS4CFT3.D4FluxActualBargmannDistinctPacketGram

/-! # Rank-independent collision packet expansion of arbitrary trace words

Recursively adding an actual mixed trace to a distinct-color
packet either creates a new distinct row or merges with one
of its existing rows. Iterating the checked actual trace
recurrence gives a finite list of positive mixed-row packets
with integer multiplicities (repetitions retained). The list
depends only on the operator labels, not on N; existing
finite-rank vanishing is automatic. This is a constructive
all-rank expansion of genuine trace products into the
collision-free Gaussian-orthogonal length sectors. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannTraceCollisionPackets
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualMultiflavorResidualRing (trace)
open D4FluxActualMultiflavorDistinctTraces (actual_recurrence distinct_empty distinctRows)
open D4FluxActualUniversalTraceCollisionRelations (Letter merged merged_val)
open D4FluxActualBargmannDistinctPacketGram (packet)
variable {k:ℕ}
abbrev Packet (k:ℕ):=Σm:ℕ,Fin m→Letter k
def packetPoly (N:ℕ) (p:Packet k):Polys N:=packet N p.2
def insertPacket (r:Letter k) (p:Packet k):List (Packet k):=
  ⟨p.1+1,Fin.cons r p.2⟩::List.ofFn (fun j:Fin p.1=>⟨p.1,merged r p.2 j⟩)
def packets : (m:ℕ)→(Fin m→Letter k)→List (Packet k)
  | 0,v=>[⟨0,v⟩]
  | m+1,v=>(packets m (fun i=>v i.succ)).flatMap (insertPacket (v 0))
theorem actual_insert (N:ℕ) (r:Letter k) (p:Packet k):
    trace r.val*packetPoly N p=((insertPacket r p).map (packetPoly N)).sum:=by
  obtain ⟨m,v⟩:=p
  have V:(fun i=>(Fin.cons (α:=fun _=>Letter k) r v i).val)=Fin.cons r.val (fun i=>(v i).val):=by
    funext i;cases i using Fin.cases <;>rfl
  simp only [insertPacket,List.map_cons,List.sum_cons,List.map_ofFn,List.sum_ofFn,packetPoly,packet]
  change trace r.val*distinctRows (fun i=>(v i).val)=
    distinctRows (fun i=>(Fin.cons (α:=fun _=>Letter k) r v i).val)+
      ∑j:Fin m,distinctRows (fun i=>(merged r v j i).val)
  rw [V]
  simp_rw [merged_val]
  exact actual_recurrence (N:=N) r.val (fun i=>(v i).val)
theorem sum_flatten {ι τ R:Type*} [AddMonoid R] (L:List ι) (F:ι→List τ) (G:τ→R):
    ((L.flatMap F).map G).sum=(L.map (fun i=>((F i).map G).sum)).sum:=by
  induction L with
  | nil=>rfl
  | cons a L IH=>simp [List.flatMap_cons,IH]
theorem actual_packets (N:ℕ) (m:ℕ) (v:Fin m→Letter k):
    (∏i:Fin m,trace (v i).val)=((packets m v).map (packetPoly N)).sum:=by
  induction m with
  | zero=>simp [packets,packetPoly,packet,distinct_empty]
  | succ m IH=>
    rw [Fin.prod_univ_succ,IH,packets,sum_flatten]
    simp_rw [←actual_insert,List.sum_map_mul_left]
theorem length_insert_bound (r:Letter k) (p q:Packet k) (h:q∈insertPacket r p):
    q.1≤p.1+1:=by
  simp only [insertPacket,List.mem_cons,List.mem_ofFn] at h
  rcases h with rfl|⟨j,rfl⟩ <;>simp
theorem packet_length_bound (m:ℕ) (v:Fin m→Letter k) (p:Packet k)
    (h:p∈packets m v):p.1≤m:=by
  induction m generalizing p with
  | zero=>simpa [packets] using congrArg Sigma.fst (List.mem_singleton.mp h)
  | succ m IH=>
    rw [packets,List.mem_flatMap] at h
    obtain ⟨q,hq,hp⟩:=h
    have E:=length_insert_bound _ q p hp
    have J:=IH _ q hq
    omega
end AdS4CFT3.D4FluxActualBargmannTraceCollisionPackets
#print axioms AdS4CFT3.D4FluxActualBargmannTraceCollisionPackets.actual_packets
#print axioms AdS4CFT3.D4FluxActualBargmannTraceCollisionPackets.packet_length_bound
