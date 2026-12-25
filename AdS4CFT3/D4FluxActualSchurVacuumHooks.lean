import AdS4CFT3.D4FluxActualSchurRibbonStrip

/-! # Exact finite-N trace excitation of the filled Fermi sea

At the empty magnetic profile any positive power sum raises an
occupation by d. If and only if the new level lies beyond the filled
sea, the term survives. The resulting ordered GNO profile is the
hook with d-r boxes in the last row and r entries equal to one,
r being the number of levels crossed. This gives the actual
finite-N trace-to-Schur mixing before imposing any interacting
SCFT two-point normalization or monopole OPE. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSchurVacuumHooks
open MvPolynomial
open D4FluxHalfBPSFermiSea
open D4FluxActualDressedAlternantPieri (Polys raise powerSum)
open D4FluxActualSchurQuotient (dressedSchur schur)
open D4FluxActualSchurFermiDictionary (state)
open D4FluxActualSchurSignedPowerTransition
open D4FluxActualSchurCrossingParity
open D4FluxActualSchurRibbonStrip
def vacuum (N:ℕ):GNO N:=⟨fun _=>0,fun _ _ _=>le_rfl⟩
theorem vacuum_fill (N:ℕ):fill (vacuum N)=ground N:=by
  apply Subtype.ext;funext i;simp [fill,vacuum,ground]
theorem vacuum_polynomial (N k:ℕ) (a:Fin 4):state k a (vacuum N)=1:=by
  rw [state,vacuum_fill]
  change D4FluxActualSchurQuotient.dress k a (schur (fun i:Fin N=>i.val))=_
  rw [D4FluxActualSchurQuotient.vacuum,map_one]
theorem vacuum_shift {N:ℕ} (d:ℕ) (i l:Fin N):
    shifted (vacuum N) d i l=l.val+if l=i then d else 0:=by
  simp [shifted,vacuum_fill,ground,raise]
theorem vacuum_valid_iff {N:ℕ} {d:ℕ} (hd:0<d) (i:Fin N):
    Valid (vacuum N) d i ↔ N ≤ i.val + d:=by
  constructor
  · intro h
    by_contra! H
    let l:Fin N:=⟨i.val+d,H⟩
    have ne:l≠i:=by intro E;have T:=congrArg Fin.val E;change i.val+d=i.val at T;omega
    have E:shifted (vacuum N) d i l=shifted (vacuum N) d i i:=by
      simp [vacuum_shift,ne,l]
    exact ne (h E)
  · intro h
    intro l j E
    simp only [vacuum_shift] at E
    by_cases L:l=i
    · subst l
      by_cases J:j=i
      · exact J.symm
      · simp [J] at E
        have B:=j.isLt;omega
    · by_cases J:j=i
      · subst j; simp [L] at E
        have B:=l.isLt;omega
      · apply Fin.ext;simpa [L,J] using E
theorem vacuum_landing_last {N:ℕ} {d:ℕ} (hd:0<d) (i:Fin (N+1))
    (h:Valid (vacuum (N+1)) d i):
    endRow (vacuum (N+1)) d i=Fin.last N:=by
  have H : N + 1 ≤ i.val + d:=(vacuum_valid_iff hd i).mp h
  have E:Fin.last N∈landingSet (fill (vacuum (N+1))) i d:=by
    simp [landingSet,vacuum_fill,ground];omega
  apply le_antisymm (Fin.le_last _)
  exact (landingSet (fill (vacuum (N+1))) i d).le_max' _ E
def hook {N:ℕ} (d:ℕ) (i:Fin (N+1)) (H : N + 1 ≤ i.val + d):GNO (N+1):=by
  refine ⟨fun l=>if l < i then 0 else if l=Fin.last N then d-(N-i.val) else 1,?_⟩
  intro l j hl
  have L:l.val≤j.val:=hl
  have I:i.val≤N:=i.isLt |> Nat.le_of_lt_succ
  have B:1≤d-(N-i.val):=by omega
  by_cases A : l < i
  · simp [A]
  · have J : ¬j < i:=fun e=>A (lt_of_le_of_lt hl e)
    simp only [A,J,if_false]
    by_cases E:l=Fin.last N
    · subst l;have F:j=Fin.last N:=le_antisymm (Fin.le_last _) hl;simp [F]
    · by_cases F:j=Fin.last N
      · simp [E,F,B]
      · simp [E,F]
theorem actual_hook_shape {N:ℕ} {d:ℕ} (hd:0<d) (i:Fin (N+1))
    (h:Valid (vacuum (N+1)) d i):
    result (vacuum (N+1)) d i h=hook d i ((vacuum_valid_iff hd i).mp h):=by
  have E:=vacuum_landing_last hd i h
  apply Subtype.ext;funext l
  change (result (vacuum (N+1)) d i h).val l=
    if l < i then 0 else if l=Fin.last N then d-(N-i.val) else 1
  by_cases B : l < i
  · rw [if_pos B,outside_unchanged _ _ _ _ h (Or.inl B)];rfl
  · rw [if_neg B]
    by_cases L:l=Fin.last N
    · subst l
      simp only [ite_true]
      have T:=terminal_row (vacuum (N+1)) d i h
      rw [E] at T
      have V:(vacuum (N+1)).val i=0:=rfl
      rw [V,zero_add,Fin.val_last] at T
      have I:i.val≤N:=Nat.le_of_lt_succ i.isLt
      omega
    · rw [if_neg L]
      have C:l<Fin.last N:=lt_of_le_of_ne (Fin.le_last l) L
      have D:l<endRow (vacuum (N+1)) d i:=by rw [E];exact C
      rw [intermediate_row _ _ _ _ h (le_of_not_gt B) D];rfl
theorem actual_vacuum_sign {N:ℕ} {d:ℕ} (hd:0<d) (i:Fin (N+1))
    (h:Valid (vacuum (N+1)) d i):
    reorderedSign (vacuum (N+1)) d i=(-1:ℂ)^(N-i.val):=by
  rw [exact_reordering_parity _ _ _ h]
  change (-1:ℂ)^((endRow (vacuum (N+1)) d i).val-i.val)=_
  rw [vacuum_landing_last hd i h];rfl
/-- The exact trace is a sum of hook Schurs truncated by the finite
    number of branes, with alternating signs determined by crossings. -/
theorem actual_trace_hooks {N k d:ℕ} [NeZero k] (hd:0<d) (a:Fin 4):
    powerSum (N:=N+1) k a d=
      ∑i:Fin (N+1),if H:N + 1 ≤ i.val + d then
        C ((-1:ℂ)^(N-i.val))*state k a (hook d i H) else 0:=by
  classical
  have E:=actual_signed_transition k d a (vacuum (N+1))
  rw [vacuum_polynomial,mul_one] at E
  rw [E];apply Finset.sum_congr rfl;intro i _
  by_cases H:N + 1 ≤ i.val + d
  · have V:Valid (vacuum (N+1)) d i:=(vacuum_valid_iff hd i).mpr H
    simp only [dif_pos V,dif_pos H,actual_vacuum_sign hd i V]
    have D:=actual_hook_shape hd i V
    change shiftedMagnetic (vacuum (N+1)) d i V=hook d i H at D
    rw [D]
  · have V:¬Valid (vacuum (N+1)) d i:=fun v=>H ((vacuum_valid_iff hd i).mp v)
    simp [H,V]
end AdS4CFT3.D4FluxActualSchurVacuumHooks
#print axioms AdS4CFT3.D4FluxActualSchurVacuumHooks.actual_trace_hooks
