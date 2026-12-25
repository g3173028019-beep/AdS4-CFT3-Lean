import AdS4CFT3.D4FluxActualBargmannMultiflavorTraceAdjoint

/-! # Trace lowering preserves the genuine residual phase/Weyl ring

The exact coefficient of every iterated derivative is supported
only where adding back the removed Cartesian occupation gives
an original supported monomial. A row derivative of allowed
total k-charge therefore preserves every residual phase
condition. Under an actual color permutation the differential
word transforms into the permuted row word; summing rows is
Weyl invariant. Thus the actual adjoint of allowed trace
multiplication closes on the genuine classical protected ring
in the specified diagonal Gaussian model. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannTraceLoweringPhysical
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorPhysicalSelection (Slot)
open D4FluxActualSingleFlavorDressingImage (ActualExponent permuteSlots)
open D4FluxActualMultiflavorResidualRing
  (Row allowed row weight rowExponent rowExponent_entry physicalRing physical_test WeylInvariant)
open D4FluxActualBargmannMultiflavorTraceAdjoint (loweringPower rowLowering traceLowering)
variable {N k:ℕ}
theorem derivative_support (i:Slot N) (F:Polys N) (d:ActualExponent N)
    (h:d∈(pderiv i F).support):d+Finsupp.single i 1∈F.support:=by
  have E:=mem_support_iff.mp h
  rw [coeff_pderiv] at E
  exact mem_support_iff.mpr (fun H=>E (by rw [H,zero_mul]))
theorem power_support (i:Slot N) (n:ℕ) (F:Polys N) (d:ActualExponent N)
    (h:d∈(loweringPower i n F).support):d+Finsupp.single i n∈F.support:=by
  induction n generalizing d with
  | zero=>simpa [loweringPower] using h
  | succ n IH=>
    have E:(loweringPower i (n+1) F)=pderiv i (loweringPower i n F):=by
      simp [loweringPower,Function.iterate_succ_apply']
    rw [E] at h
    have J:=IH _ (derivative_support i _ _ h)
    rw [add_assoc,←Finsupp.single_add,add_comm 1 n] at J
    exact J
theorem row_support (i:Fin N) (r:Row) (F:Polys N) (d:ActualExponent N)
    (h:d∈(rowLowering i r F).support):d+rowExponent i r∈F.support:=by
  unfold rowLowering at h
  have H3:=power_support (i,3) (r 3) _ _ h
  have H2:=power_support (i,2) (r 2) _ _ H3
  have H1:=power_support (i,1) (r 1) _ _ H2
  have H0:=power_support (i,0) (r 0) F _ H1
  rw [rowExponent,Fin.sum_univ_four]
  convert H0 using 1 <;> abel
theorem trace_support (r:Row) (F:Polys N) (d:ActualExponent N)
    (h:d∈(traceLowering r F).support):∃i:Fin N,d+rowExponent i r∈F.support:=by
  have E:=mem_support_iff.mp h
  rw [traceLowering,coeff_sum] at E
  by_contra! Z
  apply E
  apply Finset.sum_eq_zero
  intro i _
  apply notMem_support_iff.mp
  exact fun H=>Z i (row_support i r F d H)
theorem row_shift_weight (d:ActualExponent N) (i j:Fin N) (r:Row):
    weight (row (d+rowExponent i r) j)=weight (row d j)+(if i=j then weight r else 0):=by
  simp only [weight,row,Finsupp.add_apply,rowExponent_entry,Finset.sum_add_distrib]
  by_cases H:i=j <;> simp [H]
theorem allowed_of_shift {d:ActualExponent N} {i:Fin N} {r:Row}
    (h:allowed k (d+rowExponent i r)) (hr:k∣weight r):allowed k d:=by
  intro j
  have E:=h j
  rw [row_shift_weight] at E
  by_cases H:i=j
  · rw [if_pos H] at E
    have J:=Nat.dvd_sub E hr
    simpa using J
  · simpa [H] using E
theorem permutation_injective (π:Equiv.Perm (Fin N)):Function.Injective (permuteSlots π):=by
  rintro ⟨i,a⟩ ⟨j,b⟩ E
  simp only [permuteSlots,Prod.mk.injEq] at E
  exact Prod.ext (π.injective E.1) E.2
theorem power_rename (π:Equiv.Perm (Fin N)) (i:Slot N) (n:ℕ) (F:Polys N):
    loweringPower (permuteSlots π i) n (rename (permuteSlots π) F)=
      rename (permuteSlots π) (loweringPower i n F):=by
  induction n with
  | zero=>rfl
  | succ n IH=>
    simp only [loweringPower,Function.iterate_succ_apply'] at IH ⊢
    rw [IH,pderiv_rename (permutation_injective π)]
theorem row_rename (π:Equiv.Perm (Fin N)) (i:Fin N) (r:Row) (F:Polys N):
    rowLowering (π i) r (rename (permuteSlots π) F)=rename (permuteSlots π) (rowLowering i r F):=by
  unfold rowLowering
  have E(a:Fin 4):permuteSlots π (i,a)=(π i,a):=rfl
  simp_rw [←E,power_rename]
theorem trace_rename (π:Equiv.Perm (Fin N)) (r:Row) (F:Polys N):
    traceLowering r (rename (permuteSlots π) F)=rename (permuteSlots π) (traceLowering r F):=by
  rw [traceLowering,traceLowering,map_sum,←Equiv.sum_comp π
    (fun i=>rowLowering i r (rename (permuteSlots π) F))]
  apply Finset.sum_congr rfl
  intro i _
  exact row_rename π i r F
theorem actual_lowering_physical [NeZero k] (r:Row) (hr:k∣weight r)
    (F:Polys N) (h:F∈physicalRing N k):traceLowering r F∈physicalRing N k:=by
  rw [physical_test] at h ⊢
  refine ⟨?_,?_⟩
  · intro d hd
    obtain ⟨i,hi⟩:=trace_support r F d hd
    exact allowed_of_shift (h.1 _ hi) hr
  · intro π
    rw [←trace_rename,h.2 π]
end AdS4CFT3.D4FluxActualBargmannTraceLoweringPhysical
#print axioms AdS4CFT3.D4FluxActualBargmannTraceLoweringPhysical.actual_lowering_physical
