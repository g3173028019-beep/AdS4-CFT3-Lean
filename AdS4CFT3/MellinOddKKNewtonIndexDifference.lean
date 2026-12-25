import AdS4CFT3.MellinOddKKDescendantColumnProfile
/-!
# Multiplication by the Newton node in the original marker basis

The actual radial profile grows by a quadratic in the integer
column occupancy. Multiplication by the node is tridiagonal
on finite-difference coefficients at zero, including the
zero-index boundary. Thus raising the radial depth can be
proved by a finite local recurrence rather than repeatedly
expanding the high-degree marked polynomial.
-/
namespace AdS4CFT3.MellinOddKKNewtonIndexDifference
open Finset Function fwdDiff
open MellinOddKKDescendantColumnMarker (delta)
noncomputable section

theorem diff (f:ℕ→ℚ) (j:ℕ):(fwdDiff 1)^[j] f 0=delta f j:=by
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [delta,nsmul_eq_mul,mul_one,zero_add,zsmul_eq_mul,
    Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,Nat.cast_id]

theorem shifted (f:ℕ→ℚ) (j:ℕ):
    delta (fun k=>f (k+1)) j=delta f (j+1)+delta f j:=by
  rw [←diff,←diff,←diff,fwdDiff_iter_comp_add]
  rw [iterate_succ_apply',fwdDiff]
  simp only [zero_add,sub_add_cancel]

theorem index_succ (f:ℕ→ℚ) (j:ℕ):
    delta (fun k=>(k:ℚ)*f k) (j+1)=(j+1:ℕ)*(delta f (j+1)+delta f j):=by
  rw [←shifted]
  unfold delta
  rw [sum_range_succ',mul_sum]
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero]
  apply sum_congr rfl;intro k hk
  have K:k≤j:=by have:=mem_range.mp hk;omega
  rw [show j+1-(k+1)=j-k by omega]
  have C:((j+1:ℕ):ℚ)*(j.choose k:ℚ)=((j+1).choose (k+1):ℚ)*(k+1:ℕ):=by
    exact_mod_cast Nat.add_one_mul_choose_eq j k
  push_cast at C ⊢
  linear_combination (-1:ℚ)^(j-k)*f (k+1)*(-C)

theorem index (f:ℕ→ℚ) (j:ℕ):
    delta (fun k=>(k:ℚ)*f k) j=(j:ℚ)*(delta f j+delta f (j-1)):=by
  cases j with
  | zero=>norm_num [delta]
  | succ j=>simpa using index_succ f j

theorem square (f:ℕ→ℚ) (j:ℕ):
    delta (fun k=>(k:ℚ)^2*f k) j=
      (j:ℚ)^2*delta f j+(j:ℚ)*(2*(j:ℚ)-1)*delta f (j-1)+
        (j:ℚ)*(j-1)*delta f (j-2):=by
  have E:(fun k:ℕ=>(k:ℚ)^2*f k)=(fun k:ℕ=>(k:ℚ)*((k:ℚ)*f k)):=by funext k;ring
  rw [E,index,index,index]
  rcases j with _|j
  · norm_num
  rcases j with _|j
  · norm_num
  · rw [show j.succ.succ-1=j.succ by omega,show j.succ-1=j by omega,
      show j.succ.succ-2=j by omega]
    push_cast
    ring

theorem linear (c d e:ℚ) (f:ℕ→ℚ) (j:ℕ):
    delta (fun k:ℕ=>(c+d*(k:ℚ)+e*(k:ℚ)^2)*f k) j=
      c*delta f j+d*delta (fun k:ℕ=>(k:ℚ)*f k) j+
        e*delta (fun k:ℕ=>(k:ℚ)^2*f k) j:=by
  unfold delta
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro k hk;ring

#print axioms square
end
end AdS4CFT3.MellinOddKKNewtonIndexDifference
