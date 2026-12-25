import AdS4CFT3.D4FluxActualAmbientHodgeStar

/-! # Exterior creation in the ordered ambient coframe

The sign of wedge insertion into an arbitrary ordered exterior
basis element is the parity of the number of existing indices below
the inserted index. This is the actual exterior multiplication from
the zero-quadratic Clifford realization, not an assignment of a
formal sign table. The proof uses sorted minimum insertion and the
checked ambient CAR. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualExteriorBasisCreation
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (A cov basis wA cA wA_apply wwA cwA)
open D4FluxActualAmbientHodgeStar (S exbasis cobasis)

def lower (i:Axis) (s:S):ℕ:=(s.filter fun j=>j < i).card

/-- The actual exterior basis consists of ordered wedge products.
The small local bridge keeps the basis calculus independent of
polynomial restriction, spherical derivatives and spectral results. -/
theorem basis_sorted (s:S):
    exbasis s=((s.sort (·≤·)).map cov).prod:=by
  have H:exbasis s=ExteriorAlgebra.ιMulti_family ℂ s.card cobasis (Set.powersetCard.prodEquiv.symm s).2:=ExteriorAlgebra.basis_apply cobasis s
  rw [H]
  simp only [ExteriorAlgebra.ιMulti_family,ExteriorAlgebra.ιMulti_apply]
  let f:=Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.prodEquiv.symm s).2
  have E:List.ofFn f=s.sort:=by
    rw [List.ofFn_eq_map]
    exact Finset.listMap_orderEmbOfFin_finRange _ _
  rw [←E,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  change ExteriorAlgebra.ι ℂ (cobasis (f i))=cov (f i)
  rw [show cobasis (f i)=basis (f i) by simp [cobasis,basis,Pi.basisFun_apply]]
  rfl
theorem basis_empty:exbasis (∅:S)=1:=by rw [basis_sorted];simp
theorem basis_insert_min {i:Axis} {s:S} (h:∀a∈s,i < a):
    exbasis (insert i s)=wA i (exbasis s):=by
  have hn:i∉s:=fun hi=>lt_irrefl i (h _ hi)
  rw [basis_sorted,basis_sorted,Finset.sort_insert _ (fun j hj=>(h j hj).le) hn]
  rfl

theorem wedge_anti (i j:Axis) (a:A):wA i (wA j a)= -wA j (wA i a):=
  eq_neg_iff_add_eq_zero.mpr (wwA i j a)
theorem wedge_square (i:Axis) (a:A):wA i (wA i a)=0:=by
  have H:=wwA i i a
  have E:(2:ℂ) • wA i (wA i a)=0:=by rw [two_smul,H]
  exact (smul_eq_zero.mp E).resolve_left (by norm_num)

theorem lower_empty (i:Axis):lower i ∅=0:=by simp [lower]
theorem lower_zero {i:Axis} {s:S} (h:∀a∈s,i≤a):lower i s=0:=by
  unfold lower
  have H:s.filter (fun j=>j < i)=∅:=by
    ext j
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
    exact fun hj=>not_lt_of_ge (h j hj.1) hj.2
  rw [H,Finset.card_empty]
theorem lower_insert_lt {i a:Axis} {s:S} (hne:a∉s) (h:a < i):
    lower i (insert a s)=lower i s+1:=by
  unfold lower
  rw [Finset.filter_insert,if_pos h,Finset.card_insert_of_notMem]
  exact fun ha=>hne (Finset.mem_filter.mp ha).1

theorem creation_in (i:Axis) (s:S) (hi:i∈s):wA i (exbasis s)=0:=by
  induction s using Finset.induction_on_min with
  | empty=>simp at hi
  | insert a s h IH=>
    rw [basis_insert_min h]
    rcases Finset.mem_insert.mp hi with E|E
    · subst a;exact wedge_square i _
    · rw [wedge_anti,IH E,map_zero,neg_zero]

theorem creation_out (i:Axis) (s:S) (hi:i∉s):
    wA i (exbasis s)=(-1:ℂ)^lower i s • exbasis (insert i s):=by
  induction s using Finset.induction_on_min with
  | empty=>
    rw [lower_empty,pow_zero,one_smul,basis_insert_min]
    simp
  | insert a s h IH=>
    have has:a∉s:=fun ha=>lt_irrefl a (h _ ha)
    have hia:i≠a:=fun E=>hi (E ▸ Finset.mem_insert_self a s)
    have his:i∉s:=fun hx=>hi (Finset.mem_insert_of_mem hx)
    rcases lt_or_gt_of_ne hia with ilt|agt
    · have H:∀j∈insert a s,i < j:=by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact ilt
        · exact ilt.trans (h _ hj)
      rw [lower_zero (fun j hj=>(H j hj).le),pow_zero,one_smul,basis_insert_min H]
    · have H:∀j∈insert i s,a < j:=by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact agt
        · exact h _ hj
      rw [basis_insert_min h,wedge_anti,IH his,map_smul,lower_insert_lt has agt,pow_succ,
        Finset.insert_comm,basis_insert_min H,mul_smul,neg_one_smul,smul_neg]
theorem contraction_absent (i:Axis) (s:S) (hi:i∉s):cA i (exbasis s)=0:=by
  induction s using Finset.induction_on_min with
  | empty=>rw [basis_empty];exact CliffordAlgebra.contractLeft_one (Q:=D4FluxActualAmbientExteriorForms.zeroQ) (LinearMap.proj i)
  | insert a s h IH=>
    have hia:i≠a:=fun E=>hi (E ▸ Finset.mem_insert_self a s)
    have his:i∉s:=fun E=>hi (Finset.mem_insert_of_mem E)
    rw [basis_insert_min h]
    have Q:=cwA i a (exbasis s)
    rw [if_neg hia,IH his,map_zero,add_zero] at Q
    exact Q

theorem contraction_present (i:Axis) (s:S) (hi:i∈s):
    cA i (exbasis s)=(-1:ℂ)^lower i s • exbasis (s.erase i):=by
  induction s using Finset.induction_on_min with
  | empty=>simp at hi
  | insert a s h IH=>
    have has:a∉s:=fun ha=>lt_irrefl a (h _ ha)
    rcases Finset.mem_insert.mp hi with E|E
    · subst a
      rw [basis_insert_min h,lower_zero,Finset.erase_insert has,pow_zero,one_smul]
      · have Q:=cwA i i (exbasis s)
        rw [if_pos rfl,contraction_absent i s has,map_zero,add_zero] at Q
        exact Q
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact le_rfl
        · exact (h _ hj).le
    · have agt:a < i:=h i E
      have H:∀j∈s.erase i,a < j:=fun j hj=>h j (Finset.mem_of_mem_erase hj)
      have Q:=cwA i a (exbasis s)
      rw [if_neg (ne_of_gt agt),IH E,map_smul] at Q
      rw [basis_insert_min h,eq_neg_iff_add_eq_zero.mpr Q,lower_insert_lt has agt,
        Finset.erase_insert_of_ne (ne_of_lt agt),basis_insert_min H,
        pow_succ,mul_smul,neg_one_smul,smul_neg]
end D4FluxActualExteriorBasisCreation
#print axioms AdS4CFT3.D4FluxActualExteriorBasisCreation.creation_out
#print axioms AdS4CFT3.D4FluxActualExteriorBasisCreation.contraction_present
