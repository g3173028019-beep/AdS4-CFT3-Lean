import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Quantized GNO rows, the shifted radial Fermi sea and physical charge

A one-flavor half-BPS configuration has nonnegative GNO charges modulo
permutations and at most N nonzero rows. In increasing chamber order,
subtracting the filled Fermi sea converts a strictly increasing list of
radial oscillator levels into a weakly increasing list of magnetic
fluxes. This is a two-sided equivalence, not an asymptotic degeneracy
match. At level k the rescaled radial Hamiltonian has coefficient k/8;
subtract its Fermi sea, not N copies of the one-particle vacuum. -/
namespace AdS4CFT3.D4FluxHalfBPSFermiSea
abbrev GNO (N:ℕ):={m:Fin N→ℕ // Monotone m}
abbrev Occupation (N:ℕ):={u:Fin N→ℕ // StrictMono u}
def staircase (N:ℕ):ℕ:=∑i:Fin N,i.val
def boxes {N:ℕ} (m:GNO N):ℕ:=∑i,m.val i
def momentum {N:ℕ} (u:Occupation N):ℕ:=∑i,u.val i
def fill {N:ℕ} (m:GNO N):Occupation N:=
  ⟨fun i=>m.val i+i,fun {i j} h=>Nat.add_lt_add_of_le_of_lt (m.property h.le) h⟩
theorem pauli_floor {N:ℕ} (u:Occupation N) (i:Fin N):i.val≤u.val i:=by
  cases N with
  | zero=>exact Fin.elim0 i
  | succ N=>
    induction i using Fin.induction with
    | zero=>exact Nat.zero_le _
    | succ j IH=>
      have L:=u.property (Fin.castSucc_lt_succ (i:=j))
      change j.val+1≤u.val j.succ;change j.val≤u.val j.castSucc at IH
      omega
def unfill {N:ℕ} (u:Occupation N):GNO N:=by
  refine ⟨fun i=>u.val i-i.val,?_⟩
  cases N with
  | zero=>intro i;exact Fin.elim0 i
  | succ N=>
    apply Fin.monotone_iff_le_succ.mpr
    intro j;have P:=pauli_floor u j.castSucc
    have L:=u.property (Fin.castSucc_lt_succ (i:=j))
    change u.val j.castSucc-j.val≤u.val j.succ-(j.val+1)
    change j.val≤u.val j.castSucc at P;omega
theorem unfill_fill {N:ℕ} (m:GNO N):unfill (fill m)=m:=by ext i;exact Nat.add_sub_cancel _ _
theorem fill_unfill {N:ℕ} (u:Occupation N):fill (unfill u)=u:=by ext i;exact Nat.sub_add_cancel (pauli_floor u i)
def states (N:ℕ):GNO N≃Occupation N:=⟨fill,unfill,unfill_fill,fill_unfill⟩
theorem sum_occupied {N:ℕ} (m:GNO N):momentum (fill m)=boxes m+staircase N := by simp [momentum,fill,boxes,staircase,Finset.sum_add_distrib]
theorem triangular (N:ℕ):staircase N=N*(N-1)/2 := by rw [staircase,Fin.sum_univ_eq_sum_range (fun i:ℕ=>i) N,Finset.sum_range_id]
def ground (N:ℕ):Occupation N:=⟨fun i=>i.val,fun _ _ h=>h⟩
theorem sea_momentum (N:ℕ):momentum (ground N)=staircase N:=rfl
theorem minimal {N:ℕ} (u:Occupation N):momentum (ground N)≤momentum u:=Finset.sum_le_sum fun i _=>pauli_floor u i
theorem only_sea {N:ℕ} (u:Occupation N):momentum u=momentum (ground N) ↔u=ground N := by
  constructor
  · intro S
    have g:=sum_occupied (unfill u);rw [fill_unfill,S,sea_momentum] at g
    have B:boxes (unfill u)=0:=by omega
    have E:=Finset.sum_eq_zero_iff_of_nonneg (fun i (_:i∈(Finset.univ:Finset (Fin N)))=>Nat.zero_le ((unfill u).val i))
    have Z (i:Fin N):(unfill u).val i=0:=E.mp B i (Finset.mem_univ _)
    apply Subtype.ext;funext i;have T:=Z i
    change u.val i-i.val=0 at T;change u.val i=i.val;have G:=pauli_floor u i;omega
  · rintro rfl;rfl
def raw (k:ℕ) {N:ℕ} (u:Occupation N):ℚ:=(k:ℚ)/8*∑i:Fin N,(4*(u.val i:ℚ)+2)
def delta (k:ℕ) {N:ℕ} (u:Occupation N):ℚ:=raw k u-raw k (ground N)
def RCharge (k:ℕ) {N:ℕ} (m:GNO N):ℕ:=k*boxes m
theorem absolute_energy (k:ℕ) {N:ℕ} (u:Occupation N):raw k u=(k:ℚ)/8*(4*momentum u+2*N) := by
  simp [raw,momentum,Finset.sum_add_distrib,Finset.mul_sum,mul_comm]
theorem vacuum_energy (k N:ℕ):raw k (ground N)=(k:ℚ)*N^2/4 := by
  have T:2*staircase N=N*(N-1):=by rw [staircase,Fin.sum_univ_eq_sum_range (fun i:ℕ=>i) N,mul_comm,Finset.sum_range_id_mul_two]
  rw [absolute_energy,sea_momentum]
  cases N with
  | zero=>simp [staircase]
  | succ N=>
    have W:=congrArg (fun v:ℕ=>(v:ℚ)) T
    simp only [Nat.succ_sub_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_succ] at W
    push_cast;linear_combination (k:ℚ)/4*W
theorem BPS (k:ℕ) {N:ℕ} (m:GNO N):delta k (fill m)=(RCharge k m:ℚ)/2 := by
  rw [delta,absolute_energy,absolute_energy,sea_momentum,sum_occupied,RCharge];push_cast;ring
theorem fixed_charge (k:ℕ) {N:ℕ} (u:Occupation N):delta k u=(k:ℚ)*boxes (unfill u)/2 := by
  have E:=BPS k (unfill u);rw [fill_unfill,RCharge,Nat.cast_mul] at E;exact E
/-- Fixed excitation sum J gives a proper two-sided matching at every N. -/
def fixed (N J:ℕ):{m:GNO N // boxes m=J}≃{u:Occupation N // momentum u=J+staircase N} where
  toFun m:=⟨fill m.val,by rw [sum_occupied,m.property]⟩
  invFun u:=⟨unfill u.val,by have T:=sum_occupied (unfill u.val);rw [fill_unfill,u.property] at T;omega⟩
  left_inv m:=by apply Subtype.ext;exact unfill_fill _
  right_inv u:=by apply Subtype.ext;exact fill_unfill _
end AdS4CFT3.D4FluxHalfBPSFermiSea
#print axioms AdS4CFT3.D4FluxHalfBPSFermiSea.BPS
#print axioms AdS4CFT3.D4FluxHalfBPSFermiSea.fixed
