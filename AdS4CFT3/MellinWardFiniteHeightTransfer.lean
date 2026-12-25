import Mathlib.Tactic
/-!
# Finite-height inversion of the physical conformal ancestry triangle

At row (q,l) the independently established AdS4/CFT3 spin support
permits a radial ancestor (i,j) only for i<q and i+j≤q+l. The
same-row ancestors have j<l. The suitable height is 2q+l: every
allowed off-diagonal contribution strictly lowers it. This replaces
a nested symbolic recursion by a globally finite linear transfer.
The physical normalization and Mack-readout interface is separate.
-/
namespace AdS4CFT3.MellinWardFiniteHeightTransfer
open Finset

abbrev Row := ℕ→ℕ→ℚ
abbrev Weight:=ℕ→ℕ→ℕ→ℕ→ℚ

def height (q l:ℕ):ℕ:=2*q+l

theorem ancestor_radial {q l i j:ℕ} (hi:i<q) (hj:j≤l+(q-i)):
    height i j<height q l:=by unfold height;omega

theorem ancestor_angular {q l j:ℕ} (hj:j<l):height q j<height q l:=by unfold height;omega

def transfer (a:Weight) (v:Row) (q l:ℕ):ℚ:=
  (∑ i∈range q,∑j∈range (l+(q-i)+1),a q l i j*v i j)+
    ∑j∈range l,a q l q j*v q j

theorem zero (a:Weight):transfer a (fun _ _=>0)=fun _ _=>0:=by
  funext q l;simp [transfer]

theorem add (a:Weight) (u v:Row):
    transfer a (fun q l=>u q l+v q l)=fun q l=>transfer a u q l+transfer a v q l:=by
  funext q l;unfold transfer
  simp only [mul_add,sum_add_distrib];ring

theorem scale (a:Weight) (v:Row) (c:ℚ):
    transfer a (fun q l=>c*v q l)=fun q l=>c*transfer a v q l:=by
  funext q l;unfold transfer
  simp only [mul_add,mul_sum]
  congr 1
  · apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj;ring
  · apply sum_congr rfl;intro j hj;ring

theorem locality (a:Weight) (u v:Row) (q l:ℕ)
    (h:∀i j,height i j<height q l→u i j=v i j):
    transfer a u q l=transfer a v q l:=by
  unfold transfer;congr 1
  · apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj
    have I:=mem_range.mp hi;have J:=mem_range.mp hj
    rw [h i j (ancestor_radial I (by omega))]
  · apply sum_congr rfl;intro j hj;rw [h q j (ancestor_angular (mem_range.mp hj))]

def path (a:Weight) (v:Row):ℕ→Row
  | 0=>v
  | k+1=>transfer a (path a v k)

theorem nilpotent (a:Weight) (v:Row) (k:ℕ):
    ∀q l,height q l<k→path a v k q l=0:=by
  induction k with
  | zero=>intro q l h;omega
  | succ k ih=>
    intro q l h;unfold path
    rw [locality a (path a v k) (fun _ _=>0) q l (fun i j h' => ih i j (by omega)),zero]

def directed (a:Weight) (b:Row):ℕ→Row
  | 0=>fun _ _=>0
  | k+1=>fun q l=>b q l+transfer a (directed a b k) q l

theorem transfer_sum (a:Weight) (f:ℕ→Row) (n:ℕ) (q l:ℕ):
    transfer a (fun i j=>∑m∈range n,f m i j) q l=∑m∈range n,transfer a (f m) q l:=by
  induction n with
  | zero=>simp [transfer]
  | succ n ih=>
    simp only [sum_range_succ]
    rw [show transfer a (fun i j=>(∑m∈range n,f m i j)+f n i j) q l=
      transfer a (fun i j=>∑m∈range n,f m i j) q l+transfer a (f n) q l from
      congrFun (congrFun (add a _ _) q) l,ih]

/-- Each path through k strictly lower physical ancestors contributes once.
The order of summation is purely finite and uses no positivity. -/
theorem expansion (a:Weight) (b:Row) (k q l:ℕ):
    directed a b k q l=∑m∈range k,path a b m q l:=by
  induction k generalizing q l with
  | zero=>simp [directed]
  | succ k ih=>
    have F:directed a b k=(fun i j=>∑m∈range k,path a b m i j):=funext fun i=>funext fun j=>ih i j
    rw [directed,F];dsimp only;rw [transfer_sum,sum_range_succ']
    simp only [path];ring

/-- All ancestry at a fixed height is determined after exactly one more
pass. More iterations make no change at this row. -/
theorem stabilized (a:Weight) (b:Row) (q l k n:ℕ)
    (hk:height q l<k) (kn:k≤n):
    directed a b n q l=directed a b k q l:=by
  rw [expansion,expansion]
  symm;apply sum_subset (range_mono kn)
  intro m hm out
  exact nilpotent a b m q l (by simp only [mem_range] at hm out;omega)

def solution (a:Weight) (b:Row) (q l:ℕ):ℚ:=directed a b (height q l+1) q l

theorem fixed (a:Weight) (b:Row) (q l:ℕ):
    solution a b q l=b q l+transfer a (solution a b) q l:=by
  change b q l+transfer a (directed a b (height q l)) q l=_
  rw [locality a (directed a b (height q l)) (solution a b) q l]
  intro i j h
  unfold solution
  exact stabilized a b i j _ _ (by omega) (by omega)

/-- The spectrum is the unique solution of the physical triangular
source equation, without a bound on either external charge or spin. -/
theorem unique (a:Weight) (b x:Row)
    (H:∀q l,x q l=b q l+transfer a x q l):
    x=solution a b:=by
  funext q l
  let n:=height q l
  have U:∀n q l,height q l=n→x q l=solution a b q l:=by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih=>
      intro q l h
      rw [H q l,fixed a b q l,locality a x (solution a b) q l]
      intro i j lt
      exact ih (height i j) (by omega) i j rfl
  exact U n q l rfl

theorem finite_diagonal (a:Weight) (b:Row) {D q l:ℕ} (H:q+l≤D):
    solution a b q l=directed a b (2*D+1) q l:=by
  unfold solution
  symm;exact stabilized a b q l _ _ (by omega) (by unfold height;omega)

#print axioms nilpotent
#print axioms expansion
#print axioms unique
end AdS4CFT3.MellinWardFiniteHeightTransfer
