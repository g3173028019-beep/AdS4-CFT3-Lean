import AdS4CFT3.D4FluxSaturatedMagneticDeterminant
import AdS4CFT3.D4FluxFirstMagneticIndexWindow

/-! # Identifying the active oscillators at a saturating GNO background

The differential charge calibration inside the Fock determinant
matches the actual letter masses and Pauli species. For independent
left/right cocharacters, a matter oscillator is active precisely
for equal nonzero flux, the orientation required by its sign, the
scalar doublet and no angular derivative. Active adjoints are
exactly equal-flux roots. With one occupied flux, this leaves the
two charged scalars on one color pair and only the spectator U(N−1)
Weyl roots, with neither interstack matter nor charged vectors. -/
noncomputable section
namespace AdS4CFT3.D4FluxCriticalGNOOscillators
open MeasureTheory
open D4FluxNonabelianOrdinaryIndexShell (Flux Modes cost)
open D4FluxNonabelianMagneticWindow (calibration edge_score potential potential_bounds size)
open D4FluxSaturatedMagneticDeterminant (slack)
open D4FluxAllRankIndexLetterBound (sign orientation matterScore matterDegree scalarGround matter_equal)
open D4FluxAnyRankResidualWeylIntegral (Color Root root)
open D4FluxAbelianAllOrderFock (Local includeAtom charge1 deg fermion)
open D4FluxFirstMagneticIndexWindow (up down)
theorem matter_cost {n d:ℕ} (m t:Flux n) (i j:Fin n) (a:Local d):
    2*(cost m t (.inl (i,j,a)):ℤ)=matterDegree (m i) (t j) a.2.1 a.2.2.2.val := by
  rcases a with ⟨o,f,c,h⟩;cases f <;>simp [cost,deg,includeAtom,fermion,matterDegree,Int.natCast_natAbs] <;>ring
theorem matter_charge {n d:ℕ} (m t:Flux n) (i j:Fin n) (a:Local d):
    calibration m t (D4FluxNonabelianOrdinaryIndexShell.gauge (.inl (i,j,a)))=matterScore (m i) (t j) (!a.1) := by
  rcases a with ⟨o,f,c,h⟩;cases o <;>
    simp [D4FluxNonabelianOrdinaryIndexShell.gauge,edge_score,potential,matterScore,orientation,charge1,includeAtom] <;>ring
theorem matter {n d:ℕ} (m t:Flux n) (i j:Fin n) (a:Local d):
    slack m t (.inl (i,j,a))=0 ↔
      m i=t j ∧ a.2.1=false ∧ a.2.2.2.val=0 ∧ ((0<m i ∧ a.1=true) ∨ (m i<0 ∧ a.1=false)) := by
  rw [slack,sub_eq_zero,matter_cost,matter_charge,matter_equal,scalarGround]
  simp
theorem adjoint {n d:ℕ} (m t:Flux n) (a:Root n):
    slack (d:=d) m t (.inr a)=0 ↔(if a.val.1 then t else m) a.val.2.1=(if a.val.1 then t else m) a.val.2.2 := by
  rcases a with ⟨⟨b,i,j⟩,h⟩;let x:=(if b then t else m) i;let y:=(if b then t else m) j
  rw [slack,D4FluxNonabelianOrdinaryIndexShell.gauge,root,edge_score,mul_one]
  change 2*((2*(x-y).natAbs:ℕ):ℤ)-(potential m t (b,i)-potential m t (b,j))=0 ↔ x=y
  by_cases H:x=y
  · have P:potential m t (b,i)=potential m t (b,j):=by cases b <;>simp_all [potential,x,y]
    simp [H,P]
  · have g:0<(x-y).natAbs:=Int.natAbs_pos.mpr (sub_ne_zero.mpr H)
    have P:0 < |x-y|:=abs_pos.mpr (sub_ne_zero.mpr H)
    have l:=potential_bounds m t (b,i);have r:=potential_bounds m t (b,j)
    constructor
    · intro z;push_cast at z;exfalso;omega
    · intro z;exact (H z).elim
def active {n d:ℕ} (m t:Flux n):Modes n d→Prop
  | .inl (i,j,a)=>m i=t j ∧ a.2.1=false ∧ a.2.2.2.val=0 ∧ ((0<m i ∧ a.1=true) ∨ (m i<0 ∧ a.1=false))
  | .inr a=>(if a.val.1 then t else m) a.val.2.1=(if a.val.1 then t else m) a.val.2.2
theorem classification {n d:ℕ} (m t:Flux n) (a:Modes n d):slack m t a=0 ↔ active m t a := by
  rcases a with ⟨i,j,u⟩|w
  · exact matter _ _ _ _ _
  · exact adjoint _ _ _
theorem positive_matter {n d:ℕ} (i j:Fin (n+1)) (a:Local d):
    active (up n) (up n) (.inl (i,j,a)) ↔ i=0 ∧ j=0 ∧ a.1=true ∧ a.2.1=false ∧ a.2.2.2.val=0 := by
  by_cases I:i=0 <;>by_cases J:j=0 <;>simp [active,up,Pi.single_apply,I,J,and_comm,and_left_comm,and_assoc]
theorem negative_matter {n d:ℕ} (i j:Fin (n+1)) (a:Local d):
    active (down n) (down n) (.inl (i,j,a)) ↔ i=Fin.last n ∧ j=Fin.last n ∧ a.1=false ∧ a.2.1=false ∧ a.2.2.2.val=0 := by
  by_cases I:i=Fin.last n <;>by_cases J:j=Fin.last n <;>simp [active,down,Pi.single_apply,I,J,and_comm,and_left_comm,and_assoc]
theorem positive_root {n d:ℕ} (a:Root (n+1)):
    active (d:=d) (up n) (up n) (.inr a) ↔ a.val.2.1≠0 ∧ a.val.2.2≠0 := by
  rcases a with ⟨⟨b,i,j⟩,h⟩;change i≠j at h
  cases b <;>by_cases I:i=0 <;>by_cases J:j=0 <;>simp_all [active,up,Pi.single_apply] <;>exact h (I.trans J.symm)
theorem negative_root {n d:ℕ} (a:Root (n+1)):
    active (d:=d) (down n) (down n) (.inr a) ↔ a.val.2.1≠Fin.last n ∧ a.val.2.2≠Fin.last n := by
  rcases a with ⟨⟨b,i,j⟩,h⟩;change i≠j at h
  cases b <;>by_cases I:i=Fin.last n <;>by_cases J:j=Fin.last n <;>simp_all [active,down,Pi.single_apply] <;>exact h (I.trans J.symm)
theorem unit_sizes (n:ℕ):size (up n)=1 ∧ size (down n)=1 := by
  simp [size,up,down,Pi.single_apply,apply_ite abs]
end AdS4CFT3.D4FluxCriticalGNOOscillators
#print axioms AdS4CFT3.D4FluxCriticalGNOOscillators.classification
#print axioms AdS4CFT3.D4FluxCriticalGNOOscillators.positive_root
