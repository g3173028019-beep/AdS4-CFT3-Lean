import AdS4CFT3.TwistedABJMActualRelativeDeterminantSectorDecomposition
import AdS4CFT3.TwistedABJMActualSignedPressureRemainingConditions
/-! # Exact split of the physical absolute weight budget by determinant charge

Let A=Σ_o|w_o| be the complete original absolute budget, and
B=Σ_ρ|Z_ρ| the signed sector budget (take absolute value only after
summing within each determinant sector). Then |Z|≤B≤A. Each sector's
absolute orbital budget sums back to A exactly. Therefore A−B is
the total within-sector cancellation loss and B−|Z| is the remaining
cross-sector loss. This genuine refinement of the original signed
phase deficit does not infer a phase alignment that was not proved.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ a:ℂ}{Y H:Flavors}

def actualDeterminantSectorAbsoluteBudget(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(a ρ:ℂ):ℝ:=
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  ∑o:Quotient (activeWeylSetoid N k τ Y),
    if actualNormalizedRelativeDet a o=ρ then ‖physicalWeylOrbitalWeight g n Bn ny B H o‖ else 0

def actualDeterminantSignedSectorBudget(hk:0<k)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(a:ℂ):ℝ:=
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  ∑ρ:rootsOfUnity k ℂ,‖actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val‖

theorem actual_determinant_sector_absolute_dominates (ny:∀b,Y b≠0)(B:balanced Y)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a ρ:ℂ):
    ‖actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ‖≤
    actualDeterminantSectorAbsoluteBudget (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ:=by
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let D:X→ℂ:=actualNormalizedRelativeDet a
  unfold actualDeterminantSectorIndex actualAllGenusInsertedIndex actualDeterminantSectorAbsoluteBudget
  change ‖∑o:X,(if D o=ρ then (1:ℂ) else 0)*w o‖≤∑o:X,if D o=ρ then ‖w o‖ else 0
  calc
    _≤∑o:X,‖(if D o=ρ then (1:ℂ) else 0)*w o‖:=norm_sum_le _ _
    _=_:=by
      apply sum_congr rfl
      intro o _
      split_ifs <;>simp

theorem actual_determinant_sector_absolute_partition(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    (∑ρ:rootsOfUnity k ℂ,actualDeterminantSectorAbsoluteBudget (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val)=
      actualAllGenusAbsoluteSum g n Bn N k τ ny B H:=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let D:X→ℂ:=actualNormalizedRelativeDet a
  unfold actualDeterminantSectorAbsoluteBudget actualAllGenusAbsoluteSum
  change (∑ρ:rootsOfUnity k ℂ,∑o:X,if D o=(ρ.val:ℂ) then ‖w o‖ else 0)=∑o:X,‖w o‖
  rw [sum_comm]
  apply sum_congr rfl
  intro o _
  let Q:=actualNormalizedRelativeLabel hk A o
  calc
    _=(if D o=(Q.val:ℂ) then ‖w o‖ else 0):=by
      apply sum_eq_single Q
      · intro ρ _ hρ
        have E:D o≠(ρ.val:ℂ):=fun E=>hρ ((actual_normalized_relative_label_eq_iff hk A o ρ).mp E).symm
        rw [if_neg E]
      · intro E
        exact False.elim (E (mem_univ _))
    _=_:=by rw [show (Q.val:ℂ)=D o from actual_normalized_relative_label_val hk A o,if_pos rfl]

theorem actual_determinant_signed_budget_bounds(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    ‖originalActiveAllGenusIndex g n Bn N k τ ny B H‖≤
      actualDeterminantSignedSectorBudget (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a∧
    actualDeterminantSignedSectorBudget (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a≤
      actualAllGenusAbsoluteSum g n Bn N k τ ny B H:=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  constructor
  · unfold actualDeterminantSignedSectorBudget
    rw [actual_determinant_sectors_full_sum hk A ny B g n Bn]
    exact norm_sum_le _ _
  · unfold actualDeterminantSignedSectorBudget
    calc
      _≤∑ρ:rootsOfUnity k ℂ,actualDeterminantSectorAbsoluteBudget (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val:=
        sum_le_sum (fun ρ _=>actual_determinant_sector_absolute_dominates ny B g n Bn a ρ.val)
      _=_:=actual_determinant_sector_absolute_partition hk A ny B g n Bn

theorem actual_determinant_signed_budget_nonnegative(hk:0<k)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a:ℂ):
    0≤actualDeterminantSignedSectorBudget (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a:=by
  unfold actualDeterminantSignedSectorBudget
  exact sum_nonneg fun _ _=>norm_nonneg _

def actualDeterminantInternalLoss(hk:0<k)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(a:ℂ):ℝ:=
  actualAllGenusAbsoluteSum g n Bn N k τ ny B H-
    actualDeterminantSignedSectorBudget (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a

def actualDeterminantCrossSectorLoss(hk:0<k)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(a:ℂ):ℝ:=
  actualDeterminantSignedSectorBudget (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a-
    ‖originalActiveAllGenusIndex g n Bn N k τ ny B H‖

theorem actual_determinant_loss_split(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    let L:=actualDeterminantInternalLoss (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a
    let C:=actualDeterminantCrossSectorLoss (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a
    0≤L∧0≤C∧L+C=actualAllGenusAbsoluteSum g n Bn N k τ ny B H-
      ‖originalActiveAllGenusIndex g n Bn N k τ ny B H‖:=by
  dsimp only [actualDeterminantInternalLoss,actualDeterminantCrossSectorLoss]
  have E:=actual_determinant_signed_budget_bounds (N:=N) (H:=H) hk A ny B g n Bn
  exact ⟨sub_nonneg.mpr E.2,sub_nonneg.mpr E.1,by ring⟩

theorem actual_determinant_internal_loss_partition(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    actualDeterminantInternalLoss (N:=N) (k:=k) (τ:=τ) hk g n Bn ny B H a=
      ∑ρ:rootsOfUnity k ℂ,(actualDeterminantSectorAbsoluteBudget (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val-
        ‖actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val‖):=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  unfold actualDeterminantInternalLoss actualDeterminantSignedSectorBudget
  rw [sum_sub_distrib,actual_determinant_sector_absolute_partition hk A ny B g n Bn]

#print axioms actual_determinant_signed_budget_bounds
#print axioms actual_determinant_loss_split
#print axioms actual_determinant_internal_loss_partition
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
