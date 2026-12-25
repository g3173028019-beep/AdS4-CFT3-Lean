import AdS4CFT3.TwistedFlavorActualOccupancy
import Mathlib.Algebra.Order.Chebyshev
/-! # Count marked outliers by local same-sign pairs
A selected cloud distributed among Q possible labels has at least
(card B)²/Q same-label ordered pairs. No minimum occupancy is assumed. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
theorem local_count {I J:Type*}[Fintype I][Fintype J][DecidableEq J](B:Finset I)(q:I→J)(g:I→I→ℝ)(gn:∀i j,0≤g i j)
    {d:ℝ}(dn:0≤d)(same:∀i∈B,∀j∈B,q i=q j→d≤g i j):
    d*(B.card:ℝ)^2≤(Fintype.card J:ℝ)*∑i,∑j,g i j:=by
  classical
  let F:=fun t=>B.filter (fun i=>q i=t);let n:=fun t=>(F t).card
  have cnt:(∑t,(n t:ℝ))=(B.card:ℝ):=by
    have h:=Finset.sum_fiberwise B q (fun _:I=>(1:ℝ));simpa [F,n] using h
  have row(t:J)(i:I)(hi:i∈F t):d*(n t:ℝ)≤∑j,g i j:=by
    have h:=sum_le_sum (s:=F t) (fun j hj=>same i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
    simp only [sum_const,nsmul_eq_mul] at h
    change d*((F t).card:ℝ)≤_
    exact (show d*((F t).card:ℝ)≤∑j∈F t,g i j by rw [mul_comm];exact h).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _=>gn i j))
  have cell(t:J):d*(n t:ℝ)^2≤∑i∈F t,∑j,g i j:=by
    have h:=sum_le_sum (s:=F t) (fun i hi=>row t i hi)
    simp only [sum_const,nsmul_eq_mul] at h
    change (n t:ℝ)*(d*(n t:ℝ))≤_ at h
    nlinarith only [h]
  have total:=sum_le_sum (s:=univ) (fun t _=>cell t)
  rw [←mul_sum] at total;have join:=Finset.sum_fiberwise B q (fun i=>∑j,g i j)
  change (∑t,∑i∈F t,∑j,g i j)=∑i∈B,∑j,g i j at join;rw [join] at total
  have all:=total.trans (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun i _ _=>sum_nonneg (fun j _=>gn i j)))
  have sq:=_root_.sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun j=>(n j:ℝ))
  rw [cnt,card_univ] at sq
  calc
    _≤d*((Fintype.card J:ℝ)*∑j,(n j:ℝ)^2):=mul_le_mul_of_nonneg_left sq dn
    _=(Fintype.card J:ℝ)*(d*∑j,(n j:ℝ)^2):=by ring
    _≤_:=mul_le_mul_of_nonneg_left all (Nat.cast_nonneg _)
#print axioms local_count
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
