import AdS4CFT3.MellinBPSPublishedFlatPolar
import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Exact lowering in the residual 11d polarization simplex

The spin-summed source has one more free pair contraction than
the published polynomial. Reindex the three separate lowering
terms, including their degree boundary, before comparing any
coefficients. The proof is valid at X=0, Y=0 or Z=0: it never
divides by a polarization.
-/
namespace AdS4CFT3.MellinBPSFlatPolarLowering
open Finset
open MellinBPSPublishedFlatPolar (trace cycle exchange)
open MellinOddKKCompositionQuadrature (last prune)
noncomputable section

def simplex (n:ℕ) (f:ℕ→ℕ→ℕ→ℂ):ℂ:=
  ∑x∈range (n+1),∑y∈range (n-x+1),f x y (n-x-y)

theorem trace_eq (n:ℕ) (f:ℕ→ℕ→ℕ→ℂ):trace n f=simplex n f:=by
  unfold trace simplex;simp only [Fintype.sum_prod_type]
  have finRange (g:ℕ→ℂ): (∑x:Fin (n+1),g x)=∑x∈range (n+1),g x:=
    Fin.sum_univ_eq_sum_range g _
  rw [finRange (fun x=>∑y:Fin (n+1),∑z:Fin (n+1),if x+y.val+z.val=n then f x y z else 0)]
  apply sum_congr rfl;intro x hx
  rw [finRange (fun y=>∑z:Fin (n+1),if x+y+z.val=n then f x y z else 0)]
  have X:x≤n:=by have:=mem_range.mp hx;omega
  have R (y:ℕ):(∑z:Fin (n+1),if x+y+(z:ℕ)=n then f x y z else 0)=
      if x+y≤n then f x y (n-x-y) else 0:=by
    rw [Fin.sum_univ_eq_sum_range (fun z=>if x+y+z=n then f x y z else 0)]
    simpa only [Nat.add_zero,Nat.sub_zero] using last (f x y) x y 0 (M:=n) (J:=n) (by omega)
  simp only [R]
  rw [prune _ (by omega:n-x≤n) (fun y hy _=>if_neg (by omega))]
  apply sum_congr rfl;intro y hy;rw [if_pos (by have:=mem_range.mp hy;omega)]

def downX (f:ℕ→ℕ→ℕ→ℂ) (x y z:ℕ):ℂ:=if x=0 then 0 else f (x-1) y z
def downY (f:ℕ→ℕ→ℕ→ℂ) (x y z:ℕ):ℂ:=if y=0 then 0 else f x (y-1) z
def downZ (f:ℕ→ℕ→ℕ→ℂ) (x y z:ℕ):ℂ:=if z=0 then 0 else f x y (z-1)

theorem lowerX (n:ℕ) (f:ℕ→ℕ→ℕ→ℂ):trace (n+1) (downX f)=trace n f:=by
  rw [trace_eq,trace_eq];unfold simplex
  rw [sum_range_succ'];simp only [downX,ite_true,Nat.add_one_ne_zero,ite_false,
    Nat.add_sub_cancel,Finset.sum_const_zero,add_zero,Nat.add_sub_add_right]

theorem lowerY (n:ℕ) (f:ℕ→ℕ→ℕ→ℂ):trace (n+1) (downY f)=trace n f:=by
  rw [exchange (n+1) (downY f),exchange n f]
  exact lowerX n (fun x y z=>f y x z)

theorem lowerZ (n:ℕ) (f:ℕ→ℕ→ℕ→ℂ):trace (n+1) (downZ f)=trace n f:=by
  rw [cycle (n+1) (downZ f),cycle n f]
  exact lowerX n (fun x y z=>f y z x)

theorem add (n:ℕ) (f g:ℕ→ℕ→ℕ→ℂ):
    trace n (fun x y z=>f x y z+g x y z)=trace n f+trace n g:=by
  simp only [trace_eq,simplex,Finset.sum_add_distrib]

theorem coeff (n:ℕ) (C:ℂ) (f:ℕ→ℕ→ℕ→ℂ):
    trace n (fun x y z=>C*f x y z)=C*trace n f:=by
  simp only [trace_eq,simplex,mul_sum]

#print axioms lowerX
#print axioms lowerZ
end
end AdS4CFT3.MellinBPSFlatPolarLowering
