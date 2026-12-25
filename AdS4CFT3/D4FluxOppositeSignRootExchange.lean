import AdS4CFT3.D4FluxInterstackMagneticGap

/-! # Opposite signs lower the first inter-stack root-exchange threshold

At one positive and one negative color remove a scalar of each
orientation from the diagonal minimum, then insert the same
oriented root at the two *different* gauge nodes. This keeps each
individual CS charge, costs 2|m_i−m_j| in roots, and saves exactly
one full unit of scalar degree. If this is a closest pair, the
universal lower bound is attained. The two root factors are distinct;
this witness never doubles an identical fermionic/vector factor. -/
namespace AdS4CFT3.D4FluxOppositeSignRootExchange
open D4FluxAllRankIndexLetterBound
open D4FluxAllRankSignedIndexGround
open D4FluxSignedIndexGroundWitness
open D4FluxFiniteRankIndexDispersion
open D4FluxInterstackMagneticGap
def shifted {N:ℕ} (k:ℕ) (m:Flux N) (i j:Fin N):Flux N:=fun c=>k*m c-unit i c+unit j c
noncomputable def exchange {N:ℕ} (k:ℕ) (m:Flux N) (i j:Fin N):List (Mode N):=
  .vector false i j :: .vector true i j :: witness 1 (shifted k m i j)
theorem local_norm {N:ℕ} {k:ℕ} (hk:0<k) {m:Flux N} {i j:Fin N} (hi:0<m i) (hj:m j<0) (c:Fin N):
    |shifted k m i j c|=k*|m c|-unit i c-unit j c := by
  have h:0<(k:ℤ):=by exact_mod_cast hk
  have ne:i≠j:=by intro e;rw [e] at hi;omega
  by_cases a:i=c
  · subst c
    have p:=mul_pos h hi
    simp [shifted,unit,Ne.symm ne,abs_of_pos hi,abs_of_nonneg (show 0≤(k:ℤ)*m i-1 by omega)]
  · by_cases b:j=c
    · subst c
      have q:=mul_neg_of_pos_of_neg h hj
      simp [shifted,unit,ne,abs_of_neg hj,abs_of_nonpos (show (k:ℤ)*m j+1≤0 by omega)];ring
    · simp [shifted,unit,a,b,abs_mul]
theorem norm {N:ℕ} {k:ℕ} (hk:0<k) {m:Flux N} {i j:Fin N} (hi:0<m i) (hj:m j<0):
    (∑c,|shifted k m i j c|)=k*(∑c,|m c|)-2 := by
  simp_rw [local_norm hk hi hj];simp [Finset.sum_sub_distrib,←Finset.mul_sum,unit];ring
theorem preserves {N:ℕ} (k:ℕ) (m:Flux N) (i j:Fin N):Gauss k m (exchange k m i j) := by
  intro b c
  have h:=balanced 1 (shifted k m i j) b c
  cases b <;>simp [exchange,Gauss,total,charge,shifted] at h ⊢ <;>omega
theorem diagonal_witness {N:ℕ} (k:ℕ) (m:Flux N) {x:Mode N} (h:x∈witness k m):
    ∃i:Fin N,x=localMode m i := by
  obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp h
  exact ⟨i,(List.mem_replicate.mp hi).2⟩
theorem transfer_degree {N:ℕ} (m z:Flux N):
    indexDegree4 m (witness 1 z)=2*(∑i,|z i|) := by
  have ε (v:Flux N):D4FluxBareCasimirCuts.epsilon v v=0:=(D4FluxBareCasimirMatching.match_iff v v).mpr ⟨Equiv.refl _,fun _=>rfl⟩
  have E:(witness 1 z).map (degree m)=(witness 1 z).map (degree z):=by
    apply List.map_congr_left;intro x hx;obtain ⟨i,rfl⟩:=diagonal_witness 1 z hx
    simp [localMode,degree,matterDegree]
  have G:=ground 1 z
  simpa only [indexDegree4,ε,mul_zero,zero_add,one_mul,Int.natCast_one,mul_one,E] using G
theorem degree_exchange {N:ℕ} {k:ℕ} (hk:0<k) {m:Flux N} {i j:Fin N} (hi:0<m i) (hj:m j<0):
    excess m (exchange k m i j)=8*|m i-m j|-4 := by
  rw [excess_eq (preserves k m i j)]
  have E:indexDegree4 m (exchange k m i j)=indexDegree4 m (witness 1 (shifted k m i j))+8*|m i-m j|:=by
    simp [indexDegree4,exchange,degree,vectorDegree];ring
  rw [E,transfer_degree,norm hk hi hj];ring
theorem onset {N:ℕ} {k:ℕ} (hk:0<k) {m:Flux N} {δ:ℤ} (hδ:1≤δ) (sep:separated m δ)
    {i j:Fin N} (hi:0<m i) (hj:m j<0) (dist:|m i-m j|=δ):
    IsLeast {e:ℤ|∃xs:List (Mode N),Gauss k m xs ∧ containsCrossing m xs ∧ excess m xs=e} (8*δ-4) := by
  constructor
  · refine ⟨exchange k m i j,preserves k m i j,⟨.vector false i j,by simp [exchange],?_⟩,?_⟩
    · exact decide_eq_true (show m i≠m j by omega)
    · rw [degree_exchange hk hi hj,dist]
  · rintro e ⟨xs,H,c,rfl⟩;exact lower H hδ sep c
theorem same_sign_onset {N:ℕ} (k:ℕ) {m:Flux N} {δ:ℤ} (hδ:1≤δ) (sep:separated m δ) (signs:noOppositeAtGap m δ)
    {i j:Fin N} (dist:|m i-m j|=δ):
    IsLeast {e:ℤ|∃xs:List (Mode N),Gauss k m xs ∧ containsCrossing m xs ∧ excess m xs=e} (8*δ) := by
  have ne:m i≠m j:=by intro e;rw [e,sub_self,abs_zero] at dist;omega
  obtain ⟨xs,H,c,E⟩:=attained k m i j ne
  refine ⟨⟨xs,H,c,E.trans (by rw [dist])⟩,?_⟩
  rintro z ⟨ys,g,b,rfl⟩;exact stronger g hδ sep signs b
end AdS4CFT3.D4FluxOppositeSignRootExchange
#print axioms AdS4CFT3.D4FluxOppositeSignRootExchange.onset
