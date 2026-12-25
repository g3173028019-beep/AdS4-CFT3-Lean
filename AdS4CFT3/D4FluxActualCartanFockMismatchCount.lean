import AdS4CFT3.D4FluxActualCartanSpinScalarComponents

/-! # Exact Fock mismatch count for four ordinary Cartan weights

For a fixed odd quadruple of doubled charges q let the
reference sign pattern mark the positive charges. Its
minimal absolute orbital degree is sum_a (|q_a|-1)/2.
A true Fock bit pattern which mismatches this reference
in h places raises that minimal orbital degree by exactly h.
The eight Weyl kets of each chirality enumerate the four-bit
patterns of the corresponding parity, with the independent
true finite count choose(4,h) in the admissible mismatch
parity and zero otherwise.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanFockMismatchCount
open D4FluxActualCartanSpinScalarComponents (allOdd shiftedOrbit)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxActualFockPlaneSpinTurn (spinPlaneWeight_sign)
open D4FluxActualFockPlaneWeights (spinPlaneWeight2 plane_bit)
open D4FluxEightCliffordChiralRealization (Ket occ)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def positivePattern (q:Fin 4→ℤ):Fin 4→Bool:=fun a=>decide (0<q a)
def referenceChirality (w:Fin 4→Bool):Bool:=decide ((∑a:Fin 4,if w a then 1 else 0)%2=1)
def mismatch (w:Fin 4→Bool) (c:Bool) (s:Ket):ℕ:=
  ∑a:Fin 4,if w a=decide (occ c s a.val=1) then 0 else 1

def baseDegree (q:Fin 4→ℤ):ℕ:=∑a:Fin 4,((q a).natAbs-1)/2

theorem shift_per_plane (q:Fin 4→ℤ) (H:allOdd q) (c:Bool) (s:Ket) (a:Fin 4):
    (shiftedOrbit q c s a).natAbs=((q a).natAbs-1)/2+
      if positivePattern q a=decide (occ c s a.val=1) then 0 else 1:=by
  have Q:=H a
  have Nz:q a≠0:=by omega
  rcases plane_bit c s a with E|E
  · by_cases P:0<q a
    · simp [shiftedOrbit,spinPlaneWeight2,E,positivePattern,P]
      omega
    · simp [shiftedOrbit,spinPlaneWeight2,E,positivePattern,P]
      omega
  · by_cases P:0<q a
    · simp [shiftedOrbit,spinPlaneWeight2,E,positivePattern,P]
      omega
    · simp [shiftedOrbit,spinPlaneWeight2,E,positivePattern,P]
      omega

theorem actual_shifted_minimum (q:Fin 4→ℤ) (H:allOdd q) (c:Bool) (s:Ket):
    absWeight (shiftedOrbit q c s)=baseDegree q+mismatch (positivePattern q) c s:=by
  unfold absWeight baseDegree mismatch
  simp_rw [shift_per_plane q H c s]
  rw [Finset.sum_add_distrib]

theorem mismatch_bound : ∀(w:Fin 4→Bool)(c:Bool)(s:Ket),mismatch w c s≤4:=by decide

theorem exact_fock_mismatch_finite : ∀(w:Fin 4→Bool)(c:Bool)(h:Fin 5),
    ((Finset.univ:Finset Ket).filter (fun s=>mismatch w c s=h.val)).card=
      if h.val%2=(if c=referenceChirality w then 0 else 1) then (4:ℕ).choose h.val else 0:=by decide

theorem exact_fock_mismatch (w:Fin 4→Bool) (c:Bool) (h:ℕ):
    ((Finset.univ:Finset Ket).filter (fun s=>mismatch w c s=h)).card=
      if h%2=(if c=referenceChirality w then 0 else 1) then (4:ℕ).choose h else 0:=by
  by_cases H:h<5
  · exact exact_fock_mismatch_finite w c ⟨h,H⟩
  · have E:((Finset.univ:Finset Ket).filter (fun s=>mismatch w c s=h))=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s Q
      have J:=(Finset.mem_filter.mp Q).2
      have W:=mismatch_bound w c s
      omega
    rw [E,Finset.card_empty,Nat.choose_eq_zero_of_lt (by omega:4<h)]
    simp

end D4FluxActualCartanFockMismatchCount
#print axioms AdS4CFT3.D4FluxActualCartanFockMismatchCount.actual_shifted_minimum
#print axioms AdS4CFT3.D4FluxActualCartanFockMismatchCount.exact_fock_mismatch
