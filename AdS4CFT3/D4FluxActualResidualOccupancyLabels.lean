import AdS4CFT3.D4FluxActualResidualHomogeneousOrbitLabels
import Mathlib.Data.Finsupp.Multiset

/-! # Exact weighted occupation numbers for the full holomorphic Hilbert space

Each actual weighted multiset orbital label corresponds to a bosonic
occupation number for each allowed four-flavor row. The number of
occupied branes is exactly N, and the total weight is exactly D.
The genuine row labels may repeat; there is no multinomial factor
in the dimension. This converts the actual Hilbert coefficient into
a finite occupancy counting problem with all occupations ≤N. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualResidualOccupancyLabels
open D4FluxActualResidualHomogeneousOrbitLabels (RowAlphabet Label bagWeight)
open D4FluxActualMultiflavorResidualRing (weight)
local instance (k D:ℕ):DecidableEq (RowAlphabet k D):=Classical.decEq _
variable (N k D:ℕ)
abbrev Occupancies:=RowAlphabet k D→Fin (N+1)
def number (u:Occupancies N k D):ℕ:=∑r:RowAlphabet k D,(u r).val
def energy (u:Occupancies N k D):ℕ:=∑r:RowAlphabet k D,(u r).val*weight r.val
abbrev Occupation:={u:Occupancies N k D//number N k D u=N ∧ energy N k D u=D}
local instance :DecidablePred (fun u:Occupancies N k D=>number N k D u=N ∧ energy N k D u=D):=
  Classical.decPred _
instance :Fintype (Occupation N k D):=inferInstance
abbrev Counts:= {P:RowAlphabet k D→ℕ//∑r:RowAlphabet k D,P r=N}
def symEquiv:Sym (RowAlphabet k D) N≃Counts N k D:=Sym.equivNatSumOfFintype _ _
def weightHom:Multiset (RowAlphabet k D)→+ℕ where
  toFun s:=(s.map (fun r=>weight r.val)).sum
  map_zero':=by simp
  map_add' s t:=by simp
theorem weight_counts (s:Sym (RowAlphabet k D) N):
    bagWeight s=∑r:RowAlphabet k D,((symEquiv N k D s).val r)*weight r.val:=by
  classical
  let P:=symEquiv N k D s
  have E:s.val=∑r:RowAlphabet k D,(P.val r) • {r}:=by
    have M:=Sym.coe_equivNatSumOfFintype_symm_apply (RowAlphabet k D) N P
    change ((symEquiv N k D).symm P).val=_ at M
    rw [show (symEquiv N k D).symm P=s from (symEquiv N k D).symm_apply_apply s] at M
    exact M
  change weightHom k D s.val=∑r:RowAlphabet k D,P.val r*weight r.val
  rw [E,map_sum]
  apply Finset.sum_congr rfl;intro r _
  rw [map_nsmul]
  change P.val r*((({r}:Multiset (RowAlphabet k D)).map (fun r=>weight r.val)).sum)=_
  simp
def toOcc (s:Label N k D):Occupation N k D:=by
  let P:=symEquiv N k D s.val
  let u:Occupancies N k D:=fun r=>⟨P.val r,by
    apply Nat.lt_succ_of_le
    exact (Finset.single_le_sum (fun a _=>Nat.zero_le (P.val a)) (Finset.mem_univ r)).trans_eq P.property⟩
  refine ⟨u,?_⟩
  exact ⟨P.property,(weight_counts N k D s.val).symm.trans s.property⟩
def toLabel (u:Occupation N k D):Label N k D:=by
  let P:Counts N k D:=⟨fun r=>(u.val r).val,u.property.1⟩
  let s:Sym (RowAlphabet k D) N:=(symEquiv N k D).symm P
  refine ⟨s,?_⟩
  rw [weight_counts,(symEquiv N k D).apply_symm_apply]
  exact u.property.2
def occupationEquiv:Label N k D≃Occupation N k D where
  toFun:=toOcc N k D
  invFun:=toLabel N k D
  left_inv s:=by
    apply Subtype.ext
    change (symEquiv N k D).symm (symEquiv N k D s.val)=s.val
    exact (symEquiv N k D).symm_apply_apply s.val
  right_inv u:=by
    apply Subtype.ext
    funext r
    apply Fin.ext
    change ((symEquiv N k D) ((symEquiv N k D).symm (⟨fun r=>(u.val r).val,u.property.1⟩:Counts N k D))).val r=_
    rw [Equiv.apply_symm_apply]
theorem actual_label_count:Fintype.card (Label N k D)=Fintype.card (Occupation N k D):=
  Fintype.card_congr (occupationEquiv N k D)
end AdS4CFT3.D4FluxActualResidualOccupancyLabels
#print axioms AdS4CFT3.D4FluxActualResidualOccupancyLabels.occupationEquiv
