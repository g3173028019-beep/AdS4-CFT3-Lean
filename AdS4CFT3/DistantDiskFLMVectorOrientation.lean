import Mathlib.Tactic

/-!
# Orientation contraction of the CFT₃ conserved-current exchange

The standard leading vector replica/module input is the product
(2 n_A n_A+η)(2 n_B n_B+η), contracted against two copies of the
separated inversion tensor I(l). See Casini–Testé–Torroba,
arXiv:2103.15847, eqs. (4.26)–(4.27). We compute that contraction
in three-dimensional Lorentz signature, including arbitrary relative
boosts; it is not a scalar degeneracy inserted by hand.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DistantDiskFLM.Vector

abbrev V:=Fin 3→ℝ
def pair (x y : V) := -x 0*y 0+x 1*y 1+x 2*y 2
def basis (i j : Fin 3) : ℝ := if i=j then 1 else 0
def inv (l x : V) : V := fun i=>x i-2*pair l x*l i
def normal (n x : V) : V := fun i=>x i+2*pair n x*n i
def orientation (n m l : V) := 2*pair n l*pair m l-pair n m
def trace (n m l : V) := ∑i:Fin 3,normal n (inv l (normal m (inv l (basis i)))) i

theorem pair_symm (a b : V) : pair a b=pair b a := by unfold pair; ring
theorem inv_symmetric (l x y : V) : pair (inv l x) y=pair x (inv l y) := by simp only [pair,inv]; ring

theorem inv_isometry {l : V} (L : pair l l=1) (x y : V) : pair (inv l x) (inv l y)=pair x y := by
  have h : pair (inv l x) (inv l y)-pair x y=4*pair l x*pair l y*(pair l l-1) := by unfold inv pair; ring
  rw [L] at h; linarith only [h]

theorem double_inv {l : V} (L : pair l l=1) (x : V) : inv l (inv l x)=x := by
  funext i
  have H : pair l (inv l x)= -pair l x := by
    have E : pair l (inv l x)=pair l x-2*pair l x*pair l l := by unfold inv pair; ring
    rw [L] at E; linarith only [E]
  unfold inv; change x i-2*pair l x*l i-2*pair l (inv l x)*l i=x i
  rw [H]; ring

theorem conjugation {l : V} (L : pair l l=1) (m x : V) :
    inv l (normal m (inv l x))=normal (inv l m) x := by
  have e : pair l (normal m (inv l x))=pair l (inv l x)+2*pair m (inv l x)*pair l m := by simp only [pair,normal]; ring
  funext i
  have D : (inv l (inv l x)) i=x i:=congrFun (double_inv L x) i
  change normal m (inv l x) i-2*pair l (normal m (inv l x))*l i=x i+2*pair (inv l m) x*inv l m i
  rw [e,inv_symmetric l m x]; change (inv l x) i+2*pair m (inv l x)*m i-2*(pair l (inv l x)+2*pair m (inv l x)*pair l m)*l i=_
  change (inv l x) i-2*pair l (inv l x)*l i=x i at D
  rw [←D]; unfold inv; ring

theorem trace_product (n v : V) :
    (∑i:Fin 3,normal n (normal v (basis i)) i)=3+2*pair n n+2*pair v v+4*pair n v^2 := by
  simp [Fin.sum_univ_three,normal,basis,pair]; ring

theorem orientation_trace {n m l : V} (N : pair n n= -1) (M : pair m m= -1) (L : pair l l=1) :
    trace n m l=4*(orientation n m l)^2-1 := by
  unfold trace; simp_rw [conjugation L]; rw [trace_product,N,inv_isometry L,M]
  have E : pair n (inv l m)= -(orientation n m l) := by simp only [pair,inv,orientation]; ring
  rw [E]; ring

theorem equal_time_trace :
    trace (![1,0,0]:V) (![1,0,0]:V) (![0,1,0]:V)=3 := by
  rw [orientation_trace] <;> norm_num [orientation,pair]

#print axioms orientation_trace
end AdS4CFT3.DistantDiskFLM.Vector
