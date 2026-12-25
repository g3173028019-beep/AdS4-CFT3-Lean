import AdS4CFT3.D4FluxActualBargmannAllRankTraceGram

/-! # Actual finite-rank Gram polynomial degree and leading Wick coefficient

At each insertion the sole packet of maximal length is the
unmerged packet, while all collision packets have strictly
smaller length. Together with exact orthogonality of distinct
packet lengths this establishes degree ≤ min(m,n) of the
actual rank polynomial, and identifies its degree-m coefficient
for equally long words as the full compatible permutation
count times row factorials. This is the exact leading
large-rank coefficient of the explicitly calculated Gaussian
model, not of the interacting ABJM theory. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannTraceGramLeadingDegree
open Polynomial
open D4FluxActualUniversalTraceCollisionRelations (Letter)
open D4FluxActualBargmannTraceCollisionPackets (Packet packets insertPacket length_insert_bound packet_length_bound)
open D4FluxActualBargmannDistinctPacketGram (matchingCount)
open D4FluxActualBargmannTraceWordContractions (rowFact)
open D4FluxActualBargmannAllRankTraceGram (fallingPoly packetGramPoly traceGramPoly)
variable {k m n:ℕ}
theorem sole_max_packet (m:ℕ) (v:Fin m→Letter k):
    ∃L:List (Packet k),packets m v=⟨m,v⟩::L ∧ ∀p∈L,p.1<m:=by
  induction m with
  | zero=>exact ⟨[],rfl,by simp⟩
  | succ m IH=>
    let t:Fin m→Letter k:=fun i=>v i.succ
    obtain ⟨L,E,H⟩:=IH t
    let r:=v 0
    let T:=List.ofFn (fun j:Fin m=>(⟨m,D4FluxActualUniversalTraceCollisionRelations.merged r t j⟩:Packet k))
    refine ⟨T++L.flatMap (insertPacket r),?_,?_⟩
    · have V:Fin.cons r t=v:=by funext i;cases i using Fin.cases <;>rfl
      change (packets m t).flatMap (insertPacket r)=_
      rw [E,List.flatMap_cons]
      simp [insertPacket,V,T]
    · intro p hp
      rw [List.mem_append] at hp
      rcases hp with h|h
      · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp h
        exact Nat.lt_succ_self _
      · obtain ⟨q,hq,hp⟩:=List.mem_flatMap.mp h
        have J:=H q hq
        have B:=length_insert_bound r q p hp
        omega
theorem falling_monic (l:ℕ):(fallingPoly l).Monic:=by
  induction l with
  | zero=>simp [fallingPoly]
  | succ l IH=>rw [fallingPoly,Finset.prod_range_succ,←fallingPoly]
               exact IH.mul (monic_X_sub_C _)
theorem falling_degree (l:ℕ):(fallingPoly l).natDegree=l:=by
  induction l with
  | zero=>simp [fallingPoly]
  | succ l IH=>rw [fallingPoly,Finset.prod_range_succ,←fallingPoly,
      natDegree_mul (falling_monic l).ne_zero (X_sub_C_ne_zero _),IH,natDegree_X_sub_C]
theorem packet_poly_degree (p q:Packet k):(packetGramPoly p q).natDegree≤min p.1 q.1:=by
  by_cases H:p.1=q.1
  · rw [packetGramPoly,dif_pos H]
    have E:=natDegree_mul_le (p:=fallingPoly p.1)
      (q:=C ((matchingCount p.2 (fun i=>q.2 (Fin.cast H i)):ℂ)*
        ∏j:Fin p.1,(rowFact (p.2 j).val:ℂ)))
    rw [falling_degree,natDegree_C,add_zero] at E
    simpa [H] using E
  · simp [packetGramPoly,H]
theorem list_degree_bound {ι:Type*} (L:List ι) (F:ι→ℂ[X]) (b:ℕ)
    (h:∀i∈L,(F i).natDegree≤b):
      ((L.map F).sum).natDegree≤b:=by
  induction L with
  | nil=>simp
  | cons a L IH=>
    rw [List.map_cons,List.sum_cons]
    exact natDegree_add_le_of_degree_le (h a (by simp)) (IH (fun i hi=>h i (by simp [hi])))
theorem degree_bound (v:Fin m→Letter k) (w:Fin n→Letter k):
    (traceGramPoly v w).natDegree≤min m n:=by
  unfold traceGramPoly
  apply list_degree_bound
  intro p hp
  apply list_degree_bound
  intro q hq
  exact (packet_poly_degree p q).trans (min_le_min (packet_length_bound m v p hp) (packet_length_bound n w q hq))
theorem coeff_list {ι:Type*} (L:List ι) (F:ι→ℂ[X]) (d:ℕ):
    ((L.map F).sum).coeff d=(L.map (fun i=>(F i).coeff d)).sum:=by
  induction L with
  | nil=>simp
  | cons a L IH=>simp [IH]
theorem packet_top_coefficient (v w:Fin m→Letter k):
    (packetGramPoly (⟨m,v⟩:Packet k) ⟨m,w⟩).coeff m=
      (matchingCount v w:ℂ)*(∏j:Fin m,(rowFact (v j).val:ℂ)):=by
  unfold packetGramPoly
  simp only [dif_pos rfl,dif_pos True.intro,Fin.cast_eq_self,coeff_mul_C]
  have E:(fallingPoly m).coeff m=1:=by
    have T:(fallingPoly m).coeff (fallingPoly m).natDegree=1:=(falling_monic m).leadingCoeff
    simpa only [falling_degree] using T
  rw [E,one_mul]
theorem list_coeff_zero {ι:Type*} (L:List ι) (F:ι→ℂ[X]) (d:ℕ)
    (H:∀i∈L,(F i).coeff d=0):((L.map F).sum).coeff d=0:=by
  rw [coeff_list]
  induction L with
  | nil=>rfl
  | cons a L IH=>simp [H a (by simp),IH (fun i hi=>H i (by simp [hi]))]
theorem leading_Wick_coefficient (v w:Fin m→Letter k):
    (traceGramPoly v w).coeff m=(matchingCount v w:ℂ)*(∏j:Fin m,(rowFact (v j).val:ℂ)):=by
  obtain ⟨L,E,H⟩:=sole_max_packet m v
  obtain ⟨M,F,J⟩:=sole_max_packet m w
  unfold traceGramPoly
  rw [E,F,List.map_cons,List.sum_cons,coeff_add,List.map_cons,List.sum_cons,coeff_add,
    packet_top_coefficient]
  have A:((M.map (packetGramPoly (⟨m,v⟩:Packet k))).sum).coeff m=0:=by
    apply list_coeff_zero
    intro q hq
    apply coeff_eq_zero_of_natDegree_lt
    exact (packet_poly_degree _ q).trans_lt ((min_le_right _ _).trans_lt (J q hq))
  have B:((L.map (fun p=>(((⟨m,w⟩:Packet k)::M).map (packetGramPoly p)).sum)).sum).coeff m=0:=by
    apply list_coeff_zero
    intro p hp
    apply list_coeff_zero
    intro q hq
    apply coeff_eq_zero_of_natDegree_lt
    exact (packet_poly_degree p q).trans_lt ((min_le_left _ _).trans_lt (H p hp))
  rw [A,B,add_zero,add_zero]
end AdS4CFT3.D4FluxActualBargmannTraceGramLeadingDegree
#print axioms AdS4CFT3.D4FluxActualBargmannTraceGramLeadingDegree.leading_Wick_coefficient
#print axioms AdS4CFT3.D4FluxActualBargmannTraceGramLeadingDegree.degree_bound
