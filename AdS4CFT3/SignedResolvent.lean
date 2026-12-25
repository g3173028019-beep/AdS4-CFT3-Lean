import AdS4CFT3.HilbertResolvent
/-! Compact resolvents for signed Hilbert diagonals escaping in
absolute value; this covers Dirac spectra unbounded in both directions. -/
noncomputable section
namespace AdS4CFT3.SignedResolvent
open HilbertResolvent HilbertDiagonal HilbertMultiplier
open scoped ENNReal Topology LinearPMap
variable {ι 𝕜 E:Type*} [DecidableEq ι] [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable (b:HilbertBasis ι 𝕜 E) (lam:ι→ℝ) (z:𝕜)

theorem vanishes (hg:Escapes (fun i=>|lam i|)) (ε:ℝ) (hε:0<ε):∃s:Finset ι,∀i,i∉s→‖symbol lam z i‖≤ε:=by
  obtain ⟨s,hs⟩:=hg (‖z‖+1/ε);refine ⟨s,?_⟩;intro i hi
  have hd:1/ε≤‖(lam i:𝕜)-z‖:=by
    calc 1/ε ≤ |lam i|-‖z‖:=by linarith [hs i hi]
         _ = ‖(lam i:𝕜)‖-‖z‖:=by rw [RCLike.norm_ofReal]
         _ ≤ _:=norm_sub_norm_le _ _
  rw [symbol,norm_inv,←one_div];simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hε) hd

theorem compact (hg:Escapes (fun i=>|lam i|)) (hp:∀i,(lam i:𝕜)≠z):∃T:E→L[𝕜]E,Resolves (operator b lam) z T∧IsCompactOperator T:=by
  obtain ⟨s,hs⟩:=vanishes lam z hg 1 zero_lt_one
  let M:=∑i∈s,‖symbol lam z i‖
  have hM:0≤M:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hb:∀i,‖symbol lam z i‖≤1+M:=by
    intro i;by_cases hi:i∈s
    · have he:‖symbol lam z i‖≤M:=Finset.single_le_sum (fun j _=>norm_nonneg _) hi;linarith
    · linarith [hs i hi]
  have hh:0≤1+M:=by linarith
  refine ⟨multiplier b (symbol lam z) hh hb,resolves_of_symbol b lam z _ hh hb ?_,?_⟩
  · intro i;exact mul_inv_cancel₀ (sub_ne_zero.mpr (hp i))
  · exact compact_of_vanishes b _ hh hb (vanishes lam z hg)

theorem regular_iff (hg:Escapes (fun i=>|lam i|)):Regular (operator b lam) z ↔ ∀i,(lam i:𝕜)≠z:=by
  constructor
  · rintro ⟨T,_,ht⟩ i hi
    have h:=ht ⟨b i,vector_mem b lam i⟩
    change T (operator b lam ⟨b i,vector_mem b lam i⟩-z • b i)=b i at h
    rw [vector_eigen,hi,sub_self,map_zero] at h;exact b.orthonormal.ne_zero i h.symm
  · intro hp;obtain ⟨T,h,_⟩:=compact b lam z hg hp;exact ⟨T,h⟩

end AdS4CFT3.SignedResolvent
#print axioms AdS4CFT3.SignedResolvent.regular_iff
