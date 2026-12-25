import AdS4CFT3.D4FluxActualHodgePlaneOccupancy
import AdS4CFT3.D4FluxActualMixedNullVolumeHodge

/-! # Exact full null-basis diagonal of the actual middle Hodge operation

If a true exterior subset has precisely one slot in each plane,
it is uniquely one of the sixteen ordered choices. The Boolean
polarity in each plane is recovered as membership of that plane's
odd null index. The previously established actual mixed volume
Hodge sign is (-1) to the number of those odd polarities.
Otherwise one plane occupancy is different from one and its true
diagonal coefficient is zero. This yields an explicit integer
character trace formula on every charged homogeneous shell. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualNullHodgeDiagonalFormula
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientHodgeStar (S)
open D4FluxActualNullCoframeTransform (plane evenAxis oddAxis axis_cases)
open D4FluxActualHodgePlaneOccupancy (occupancy plane_pair plane_distinct exteriorDiagonal_off_single)
open D4FluxActualComplexVolumeHodge (Choices chosen pick count)
open D4FluxActualMixedNullVolumeHodge (chosen_diagonal)
open D4FluxActualChargedHodgeShellTrace (exteriorDiagonal actual_shell_trace shellStar)
open D4FluxActualNullFormGradedShell (shell ShellLabel)
def extract (s:S):Choices:=
  (decide (oddAxis 0∈s),decide (oddAxis 1∈s),decide (oddAxis 2∈s),decide (oddAxis 3∈s))
def bit (b:Choices) (a:Fin 4):Bool:=![b.1,b.2.1,b.2.2.1,b.2.2.2] a
theorem extract_bit (s:S) (a:Fin 4):bit (extract s) a=decide (oddAxis a∈s):=by
  fin_cases a <;>rfl
theorem occupancy_two (a:Fin 4) (s:S):
    occupancy a s=(if evenAxis a∈s then 1 else 0)+(if oddAxis a∈s then 1 else 0):=by
  unfold occupancy
  have E:(fun i:Axis=>if plane i=a then (1:ℕ) else 0)=
    fun i=> (if i=evenAxis a then 1 else 0)+(if i=oddAxis a then 1 else 0):=by
    funext i
    have H:=plane_pair a i
    by_cases h:i=evenAxis a
    · have N:i≠oddAxis a:=fun e=>plane_distinct a (h.symm.trans e)
      simp [h,N,D4FluxActualNullCoframeTransform.plane_even,plane_distinct]
    · by_cases g:i=oddAxis a
      · have K:oddAxis a≠evenAxis a:=Ne.symm (plane_distinct a)
        simp [g,K,D4FluxActualNullCoframeTransform.plane_odd]
      · have P:plane i≠a:=fun E=>(H.mpr E).elim (fun u=>h u.symm) (fun u=>g u.symm)
        simp [P,h,g]
  rw [E,Finset.sum_add_distrib]
  simp
theorem chosen_membership (b:Choices) (i:Axis):
    i∈chosen b↔i=pick (bit b (plane i)) (plane i):=by
  -- Only the finite eight Cartesian axes and four Boolean choices.
  revert b i
  decide
theorem chosen_extract {s:S} (hs:∀a:Fin 4,occupancy a s=1):s=chosen (extract s):=by
  ext i
  rw [chosen_membership,extract_bit]
  have K:=axis_cases i
  have O:=hs (plane i)
  rw [occupancy_two] at O
  by_cases E:oddAxis (plane i)∈s
  · have N:evenAxis (plane i)∉s:=by
      intro H
      simp [E,H] at O
    simp [E,pick]
    constructor
    · intro hi
      by_cases P:D4FluxActualNullCoframeTransform.positive i
      · rw [if_pos P] at K
        exact False.elim (N (K.symm ▸ hi))
      · rw [if_neg P] at K
        exact K.symm
    · intro hi;exact hi.symm ▸ E
  · have N:evenAxis (plane i)∈s:=by
      by_contra H
      simp [E,H] at O
    simp [E,pick]
    constructor
    · intro hi
      by_cases P:D4FluxActualNullCoframeTransform.positive i
      · rw [if_pos P] at K
        exact K.symm
      · rw [if_neg P] at K
        exact False.elim (E (K.symm ▸ hi))
    · intro hi;exact hi.symm ▸ N
def diagonalInt (s:S):ℤ:=if ∀a:Fin 4,occupancy a s=1 then (-1:ℤ)^count (extract s) else 0
theorem exact_diagonal (s:S) (hs:s.card=4):exteriorDiagonal s=(diagonalInt s:ℂ):=by
  unfold diagonalInt
  split_ifs with H
  · have E:=chosen_extract H
    conv_lhs=>rw [E,chosen_diagonal]
    push_cast
    rfl
  · obtain ⟨a,ha⟩:=not_forall.mp H
    rw [exteriorDiagonal_off_single s hs a ha,Int.cast_zero]
theorem actual_shell_integer_trace (n:ℕ) (q:ℤ):
    LinearMap.trace ℂ (shell n 4 q) (shellStar n q)=
      ((∑i:ShellLabel n 4 q,diagonalInt i.1.2.1:ℤ):ℂ):=by
  rw [actual_shell_trace,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact exact_diagonal _ i.1.2.2
end D4FluxActualNullHodgeDiagonalFormula
#print axioms AdS4CFT3.D4FluxActualNullHodgeDiagonalFormula.exact_diagonal
#print axioms AdS4CFT3.D4FluxActualNullHodgeDiagonalFormula.actual_shell_integer_trace
