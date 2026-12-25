import AdS4CFT3.MonopoleEdgeSpan
/-! Without assuming an index theorem: the full weak L² kernels of the
two Hopf-reduced monopole chiral derivatives, including the flux-zero case. -/
noncomputable section
namespace AdS4CFT3.MonopoleIndex
open OneLoop.MatrixModes MonopoleWeakCharge MonopoleWeakDirac MonopoleEdgeSpan
open scoped ComplexConjugate InnerProductSpace
theorem up_negative {w:ℤ} (hw:w<0):kernel true w=⊥:=by
  apply eq_bot_iff.mpr;intro v hv;apply testing_zero;intro z r s
  cases s with
  | succ s=>exact nonedge_up hv z r s
  | zero=>exact MonopoleWeakCharge.orthogonal (by omega : w≠(r:ℤ)-(0:ℕ)) hv.1 (actual_charge z r 0)
theorem down_positive {w:ℤ} (hw:0<w):kernel false w=⊥:=by
  apply eq_bot_iff.mpr;intro v hv;apply testing_zero;intro z r s
  cases r with
  | succ r=>exact nonedge_down hv z r s
  | zero=>exact MonopoleWeakCharge.orthogonal (by omega : w≠(0:ℕ)-(s:ℤ)) hv.1 (actual_charge z 0 s)

theorem up_nonnegative (n:ℕ):kernel true n=block n (Fin.last n):=by
  let W:=block n (Fin.last n)
  have sub:W≤kernel true n:=block_le _ _ (fun z=>by simpa using up_edge z n)
  have dis:Wᗮ ⊓ kernel true n=⊥:=by
    apply eq_bot_iff.mpr;intro v hv;apply testing_zero;intro z r s
    cases s with
    | succ s=>exact nonedge_up hv.2 z r s
    | zero=>
      by_cases hr:r=n
      · subst r
        exact (W.mem_orthogonal' v).mp hv.1 _ (by simpa [W] using actual_mem n (Fin.last n) z)
      · exact MonopoleWeakCharge.orthogonal (by omega : (n:ℤ)≠(r:ℤ)-(0:ℕ)) hv.2.1 (actual_charge z r 0)
  have eq:=Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection sub
  rw [dis,sup_bot_eq] at eq;exact eq.symm

theorem down_nonpositive (n:ℕ):kernel false (-(n:ℤ))=block n 0:=by
  let W:=block n 0
  have sub:W≤kernel false (-(n:ℤ)):=block_le _ _ (fun z=>by simpa using down_edge z n)
  have dis:Wᗮ ⊓ kernel false (-(n:ℤ))=⊥:=by
    apply eq_bot_iff.mpr;intro v hv;apply testing_zero;intro z r s
    cases r with
    | succ r=>exact nonedge_down hv.2 z r s
    | zero=>
      by_cases hs:s=n
      · subst s
        exact (W.mem_orthogonal' v).mp hv.1 _ (by simpa [W] using actual_mem n 0 z)
      · exact MonopoleWeakCharge.orthogonal (by omega : -(n:ℤ)≠(0:ℕ)-(s:ℤ)) hv.2.1 (actual_charge z 0 s)
  have eq:=Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection sub
  rw [dis,sup_bot_eq] at eq;exact eq.symm

def mPlus (p:ℤ):ℕ:=Module.finrank ℂ (kernel true (p-1))
def mMinus (p:ℤ):ℕ:=Module.finrank ℂ (kernel false (p+1))
theorem multiplicities (p:ℤ):mPlus p=p.toNat ∧ mMinus p=(-p).toNat:=by
  unfold mPlus mMinus
  rcases p with n|n
  · cases n with
    | zero=>rw [up_negative (by decide),down_positive (by decide)];simp
    | succ n=>
      change Module.finrank ℂ (kernel true (((n+1:ℕ):ℤ)-1))=_ ∧ Module.finrank ℂ (kernel false (((n+1:ℕ):ℤ)+1))=_
      rw [show ((n+1:ℕ):ℤ)-1=(n:ℤ) by push_cast;ring,up_nonnegative,rank,down_positive (by positivity)]
      simp <;> omega
  · rw [up_negative (by omega),show Int.negSucc n+1= -(n:ℤ) by omega,down_nonpositive,rank];simp
/-- The chiral index from the two complete weak nullspaces, not an input from Atiyah–Singer. -/
theorem chiral_index (p:ℤ):(mPlus p:ℤ)-mMinus p=p:=by
  rw [(multiplicities p).1,(multiplicities p).2];omega
end AdS4CFT3.MonopoleIndex
#print axioms AdS4CFT3.MonopoleIndex.chiral_index
#print axioms AdS4CFT3.MonopoleIndex.up_nonnegative
