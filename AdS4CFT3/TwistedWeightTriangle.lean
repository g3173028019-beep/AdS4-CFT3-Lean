import AdS4CFT3.TwistedWeightPairs
/-! # Exact diagonal/off-diagonal triangular decomposition
This finite identity is used before the singular large-rank limit; in
particular there is a genuine separate diagonal contribution in the matter factor. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Finset
theorem triangle_as_sum (N:ℕ)(f:ℕ→ℕ→ℝ):triangle N f=
  ∑i∈range N,∑j∈range N,if i < j then f i j else 0:=by
  unfold triangle;apply sum_congr rfl;intro i hi
  have hn:i<N:=mem_range.mp hi
  have H:N=(i+1)+neighbours N i:=by unfold neighbours;omega
  conv_rhs=>rw [H,sum_range_add]
  have L:(∑j∈range (i+1),if i < j then f i j else 0)=0:=by
    apply sum_eq_zero;intro j hj;rw [if_neg (by have:=mem_range.mp hj;omega)]
  rw [L,zero_add];apply sum_congr rfl;intro j hj
  rw [if_pos (by omega),show i+1+j=i+j+1 by omega]
theorem square_split (N:ℕ)(f:ℕ→ℕ→ℝ):
  (∑i∈range N,∑j∈range N,f i j)=(∑i∈range N,f i i)+triangle N (fun i j=>f i j+f j i):=by
  have H (i j:ℕ):f i j=(if j=i then f i i else 0)+(if i < j then f i j else 0)+(if j < i then f i j else 0):=by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.ne',not_lt.mpr h.le]
    · simp [h]
    · simp [h,h.ne,not_lt.mpr h.le]
  conv_lhs=>arg 2;ext i;arg 2;ext j;rw [H i j]
  simp_rw [sum_add_distrib]
  have diag (i:ℕ)(hi:i∈range N):(∑j∈range N,if j=i then f i i else 0)=f i i:=by simp [hi]
  rw [sum_congr rfl diag]
  have sw:(∑i∈range N,∑j∈range N,if j < i then f i j else 0)=∑i∈range N,∑j∈range N,if i < j then f j i else 0:=sum_comm
  rw [sw,triangle_as_sum];simp_rw [show ∀i j:ℕ,(if i < j then f i j+f j i else 0)=
    (if i < j then f i j else 0)+(if i < j then f j i else 0) by intro i j;split_ifs <;>simp]
  simp only [sum_add_distrib];ring
theorem triangle_congr {N:ℕ}{f g:ℕ→ℕ→ℝ}(h:∀i<N,∀j<N,i < j→f i j=g i j):triangle N f=triangle N g:=by
  unfold triangle;apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro l hl
  apply h i (mem_range.mp hi) _ _ (by omega)
  have :=mem_range.mp hl;unfold neighbours at this;omega
theorem triangle_linear (N:ℕ)(f g:ℕ→ℕ→ℝ)(a b:ℝ):
    triangle N (fun i j=>a*f i j-b*g i j)=a*triangle N f-b*triangle N g:=by
  unfold triangle;simp_rw [sum_sub_distrib,←mul_sum]
end AdS4CFT3.Twisted.RadialBethe
