import AdS4CFT3.MellinOddKKDescendantColumnMarker
/-!
# Read the marked angular column against the three finite beta functionals

Marking the first column of the 2×2 array leaves two independent
linear forms, W−(1−X) and X−(1−Y). The latter has no row variable.
This module computes their entire mixed moment from two binomial
sums, also at the negative second beta parameter of a true Mack
Newton node. No statistical-independence axiom is used.
-/
namespace AdS4CFT3.MellinOddKKDescendantColumnReadout
open Finset
open MellinOddKKPrimaryColumnCollapse (legA legB legC legD cancels Q separated castF Function3)
open MellinOddKKDirichletNodeFunctional (B node mixed)
open MellinOddKKDescendantColumnMarker (delta weighted change_basis)
noncomputable section

def W:Function3:=fun w _ _=>node w
def negX:Function3:=fun _ x _=> -(1-node x)
def X:Function3:=fun _ x _=>node x
def negY:Function3:=fun _ _ y=> -(1-node y)

theorem column:legA+legC=W+negX:=by
  funext w x y;change node w*node x+ -(1-node w)*(1-node x)=node w+ -(1-node x)
  ring

theorem base:legA+legB+legC+legD=negY+X:=by
  rw [cancels];funext w x y;change node x-(1-node y)= -(1-node y)+node x;ring

def two (M j:ℕ) (T a b:ℚ):ℚ:=
  ∑k∈range (j+1),∑l∈range (M-j+1),
    (j.choose k:ℚ)*((M-j).choose l:ℚ)*(-1:ℚ)^(j-k+l)*
      B T T k 0*B a b (M-j-l) (j-k)*B a b 0 l

theorem binomial {T a b:ℚ} (H:0<T+T) (K:0<a+b) (M j:ℕ) (h:j≤M):
    Q M T a b ((legA+legC)^j*(legA+legB+legC+legD)^(M-j))=two M j T a b:=by
  rw [column,base,add_pow,add_pow,Finset.sum_mul];unfold two
  simp only [Finset.mul_sum,map_sum]
  apply sum_congr rfl;intro k hk
  apply sum_congr rfl;intro l hl
  simp only [mem_range] at hk hl
  have E:W^k*negX^(j-k)*(j.choose k:Function3)*
        (negY^l*X^(M-j-l)*((M-j).choose l:Function3))=
      (fun w x y=>(j.choose k:ℚ)*((M-j).choose l:ℚ)*(-1:ℚ)^(j-k+l)*
        (node w^k*(1-node w)^0)*(node x^(M-j-l)*(1-node x)^(j-k))*
        (node y^0*(1-node y)^l)):=by
    funext w x y
    change node w^k* (-(1-node x))^(j-k)*(j.choose k:ℚ)*
      ((-(1-node y))^l*node x^(M-j-l)*((M-j).choose l:ℚ))=_
    rw [neg_pow (1-node x) (j-k),neg_pow (1-node y) l,pow_add]
    simp only [pow_zero,mul_one,one_mul];ring
  rw [E,separated,mixed H _ _ _ (by omega),mixed K _ _ _ (by omega),mixed K _ _ _ (by omega)]

theorem scale (M:ℕ) (T a b v:ℚ) (x:Function3):
    Q M T a b (castF v*x)=v*Q M T a b x:=by
  exact (Q M T a b).map_smul v x

theorem cast_delta (f:ℕ→ℚ) (j:ℕ):
    delta (fun k=>castF (f k)) j=castF (delta f j):=by
  funext w x y
  simp only [delta,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,Pi.one_apply,
    Pi.natCast_apply,castF]

theorem transformed {T a b:ℚ} (H:0<T+T) (K:0<a+b) (M:ℕ) (f:ℕ→ℚ):
    Q M T a b (weighted (fun k=>castF (f k)) legA legB legC legD M)=
      ∑j∈range (M+1),(M.choose j:ℚ)*delta f j*two M j T a b:=by
  rw [change_basis,map_sum]
  apply sum_congr rfl;intro j hj
  rw [cast_delta]
  have E:(M.choose j:Function3)*castF (delta f j)*(legA+legC)^j*
        (legA+legB+legC+legD)^(M-j)=
    castF ((M.choose j:ℚ)*delta f j)*((legA+legC)^j*(legA+legB+legC+legD)^(M-j)):=by
    funext w x y
    simp only [Pi.mul_apply,Pi.natCast_apply,castF];ring
  rw [E,scale,binomial H K _ _ (by have:=mem_range.mp hj;omega)]

#print axioms binomial
#print axioms transformed
end
end AdS4CFT3.MellinOddKKDescendantColumnReadout
