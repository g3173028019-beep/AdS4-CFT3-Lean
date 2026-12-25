import AdS4CFT3.HopfMajorana
import Mathlib.Tactic.FinCases

/-! Sparse integer certificate for the positive-Weyl bivectors of the actual
four-oscillator Spin(8) module. Phases 1 and i are stored separately; every
entry in the permutation/sign tables is checked against the original Fock
definition, not supplied as a representation hypothesis. -/
namespace AdS4CFT3.TrialityTable
open HopfClifford HopfMajorana
abbrev I8 := Fin 8
abbrev Plane := Fin 28

def state : I8 → State := ![∅,{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},{0,1,2,3}]
def a : Plane → Axis := ![(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,false),(0,true),(0,true),(0,true),(0,true),(0,true),(0,true),(1,false),(1,false),(1,false),(1,false),(1,false),(1,true),(1,true),(1,true),(1,true),(2,false),(2,false),(2,false),(2,true),(2,true),(3,false)]
def b : Plane → Axis := ![(0,true),(1,false),(1,true),(2,false),(2,true),(3,false),(3,true),(1,false),(1,true),(2,false),(2,true),(3,false),(3,true),(1,true),(2,false),(2,true),(3,false),(3,true),(2,false),(2,true),(3,false),(3,true),(2,true),(3,false),(3,true),(3,false),(3,true),(3,true)]
def dual : I8 → ℤ := ![1,-1,1,-1,-1,1,-1,1]
def sqphase : Plane → ℤ := ![-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def row : Plane → I8 → ℤ := ![
![-1,2,3,4,-5,-6,-7,8],
  ![-2,1,5,6,-3,-4,-8,7],
  ![-2,-1,5,6,3,4,-8,-7],
  ![-3,-5,1,7,2,8,-4,-6],
  ![-3,-5,-1,7,-2,8,4,6],
  ![-4,-6,-7,1,-8,2,3,5],
  ![-4,-6,-7,-1,-8,-2,-3,-5],
  ![-2,-1,-5,-6,-3,-4,-8,-7],
  ![-2,1,-5,-6,3,4,-8,7],
  ![-3,5,-1,-7,2,8,-4,6],
  ![-3,5,1,-7,-2,8,4,-6],
  ![-4,6,7,-1,-8,2,3,-5],
  ![-4,6,7,1,-8,-2,-3,5],
  ![-1,2,-3,-4,5,6,-7,8],
  ![-5,3,-2,-8,1,7,-6,4],
  ![-5,3,2,-8,-1,7,6,-4],
  ![-6,4,8,-2,-7,1,5,-3],
  ![-6,4,8,2,-7,-1,-5,3],
  ![-5,-3,-2,-8,-1,-7,-6,-4],
  ![-5,-3,2,-8,1,-7,6,4],
  ![-6,-4,8,-2,7,-1,5,3],
  ![-6,-4,8,2,7,1,-5,-3],
  ![-1,-2,3,-4,5,-6,7,8],
  ![-7,-8,4,-3,6,-5,1,2],
  ![-7,-8,4,3,6,5,-1,-2],
  ![-7,-8,-4,-3,-6,-5,-1,-2],
  ![-7,-8,-4,3,-6,5,1,2],
  ![-1,-2,-3,4,-5,6,7,8]]
def comp (r : I8) : I8 := Fin.rev r
def entry (p : Plane) (r c : I8) : ℤ :=
  if (row p r).natAbs=c.val+1 then (row p r).sign else 0

theorem state_injective : Function.Injective state := by decide
theorem state_even : ∀ r, Even (state r).card := by decide
theorem state_exhaust : ∀ s : State, Even s.card → ∃ r,state r=s := by decide
theorem state_compl : ∀ r, state (comp r)=(state r)ᶜ := by decide
theorem comp_comp : ∀ r, comp (comp r)=r := by decide
theorem dual_correct : ∀ r, dual r=dualSign (state r) := by decide
def code (x : Axis) : ℕ := 2*x.1.val+x.2.toNat
theorem plane_order : ∀ p, code (a p)<code (b p) := by decide
theorem plane_cover : ∀ i j, code i<code j → ∃ p, a p=i ∧ b p=j := by decide
theorem all_pairs : ∀ (i j : Axis), i≠j → (∃ p, a p=i ∧ b p=j) ∨ (∃ p,a p=j ∧ b p=i) := by decide
theorem plane_inj : ∀ p q, a p=a q → b p=b q → p=q := by decide
theorem plane_ne : ∀ p, a p≠b p := by decide
theorem parity_correct : ∀ p, sqphase p=(if (a p).2 then -1 else 1)*(if (b p).2 then -1 else 1) := by decide

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem entries_correct : ∀ (p : Plane) (r c : I8), entry p r c=
  if toggle (b p).1 (toggle (a p).1 (state r))=state c then
    oscSign (a p) (state r)*oscSign (b p) (toggle (a p).1 (state r)) else 0 := by decide

theorem target_even : ∀ (p : Plane) (r : I8), ∃ c, toggle (b p).1 (toggle (a p).1 (state r))=state c := by decide

end AdS4CFT3.TrialityTable
#print axioms AdS4CFT3.TrialityTable.entries_correct
