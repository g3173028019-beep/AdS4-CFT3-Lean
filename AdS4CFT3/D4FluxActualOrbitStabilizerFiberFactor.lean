import AdS4CFT3.D4FluxActualOrbitStabilizerCardinality

/-! # Exact repeated-row stabilizer factorials

A physical color permutation stabilizes an ordered brane-row
assignment precisely when it separately permutes the fibers of
each actual mixed row type. Restricting and reconstructing
the independent fiber permutations gives a genuine bijection;
therefore its stabilizer count is the product of the factorials
of actual row occupation numbers. This proof includes arbitrary
coincident and empty rows. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualOrbitStabilizerFiberFactor
open D4FluxActualResidualHomogeneousOrbitLabels (Assignment RowAlphabet Label label permute)
open D4FluxActualFiniteTupleWeylOrbits (bag)
open D4FluxActualOrbitStabilizerCardinality (G Stabilizer exact_orbit_stabilizer)
open D4FluxActualBargmannOrbitBasisNorm (fiber)
open D4FluxActualResidualHilbertSpace (representative representative_label)
local instance (k d:ℕ):DecidableEq (RowAlphabet k d):=Classical.decEq _
variable {N k d:ℕ} [NeZero k]
abbrev RowFiber (t:Assignment N k d) (r:RowAlphabet k d):Type:=
  {i:Fin N//t.val i=r}
instance (t:Assignment N k d) (r:RowAlphabet k d):Fintype (RowFiber t r):=Fintype.ofFinite _
theorem stab_preserves (t:Assignment N k d) (π:Stabilizer t) (i:Fin N):
    t.val (π.val i)=t.val i:=by
  have H:=congrArg (fun u:Assignment N k d=>u.val (π.val i)) π.property
  change t.val (π.val.symm (π.val i))=t.val (π.val i) at H
  simpa using H.symm
theorem stab_inverse_preserves (t:Assignment N k d) (π:Stabilizer t) (i:Fin N):
    t.val (π.val.symm i)=t.val i:=by
  have H:=stab_preserves t π (π.val.symm i)
  simpa using H.symm
def restrictFiber (t:Assignment N k d) (π:Stabilizer t) (r:RowAlphabet k d):Equiv.Perm (RowFiber t r) where
  toFun i:=⟨π.val i.val,(stab_preserves t π i.val).trans i.property⟩
  invFun i:=⟨π.val.symm i.val,(stab_inverse_preserves t π i.val).trans i.property⟩
  left_inv i:=Subtype.ext (π.val.symm_apply_apply i.val)
  right_inv i:=Subtype.ext (π.val.apply_symm_apply i.val)
def assemble (t:Assignment N k d) (P:∀r:RowAlphabet k d,Equiv.Perm (RowFiber t r)):Stabilizer t:=
  ⟨Equiv.ofFiberEquiv P,by
    apply Subtype.ext
    funext i
    change t.val ((Equiv.ofFiberEquiv P).symm i)=t.val i
    have H:=Equiv.ofFiberEquiv_map P ((Equiv.ofFiberEquiv P).symm i)
    rw [Equiv.apply_symm_apply] at H
    exact H.symm⟩
theorem assemble_restrict (t:Assignment N k d) (π:Stabilizer t):
    assemble t (restrictFiber t π)=π:=by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  rfl
theorem restrict_assemble (t:Assignment N k d) (P:∀r:RowAlphabet k d,Equiv.Perm (RowFiber t r)):
    restrictFiber t (assemble t P)=P:=by
  funext r
  apply Equiv.ext
  intro i
  apply Subtype.ext
  rcases i with ⟨i,hi⟩
  change (Equiv.ofFiberEquiv P i)= (P r ⟨i,hi⟩).val
  subst r
  rfl
def exactFiberStabilizer (t:Assignment N k d):
    Stabilizer t≃∀r:RowAlphabet k d,Equiv.Perm (RowFiber t r) where
  toFun:=restrictFiber t
  invFun:=assemble t
  left_inv:=assemble_restrict t
  right_inv:=restrict_assemble t
theorem row_count (t:Assignment N k d) (r:RowAlphabet k d):
    Fintype.card (RowFiber t r)=Multiset.count r (label t).val.val:=by
  classical
  rw [Fintype.card_subtype]
  change _=Multiset.count r (List.ofFn t.val:Multiset (RowAlphabet k d))
  rw [Multiset.coe_count,List.count_ofFn]
theorem exact_stabilizer_count (t:Assignment N k d):
    Fintype.card (Stabilizer t)=∏r:RowAlphabet k d,(Multiset.count r (label t).val.val).factorial:=by
  classical
  rw [Fintype.card_congr (exactFiberStabilizer t),Fintype.card_pi]
  simp_rw [Fintype.card_perm,row_count]
theorem exact_orbit_count_mul (s:Label N k d):
    (fiber s).card*(∏r:RowAlphabet k d,(Multiset.count r s.val.val).factorial)=N.factorial:=by
  have E:=exact_orbit_stabilizer s
  rw [exact_stabilizer_count,representative_label] at E
  exact E
end AdS4CFT3.D4FluxActualOrbitStabilizerFiberFactor
#print axioms AdS4CFT3.D4FluxActualOrbitStabilizerFiberFactor.exact_orbit_count_mul
