import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! A reusable contraction identity. A completeness relation on matrix
entries, verified independently in the desired Clifford representation,
implies the corresponding fully multilinear Fierz identity. -/
namespace AdS4CFT3.FierzTensor
variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]

def pairing (c : I→I) (d : I→ℂ) (u v : I→ℂ) : ℂ := ∑ i, d (c i)*u i*v (c i)
def action (z : P→ℂ) (e : P→I→I→ℂ) (p : P) (v : I→ℂ) (r : I) : ℂ :=
  ∑ j, z p*e p r j*v j

private theorem move (f : P→I→I→I→ℂ) :
    (∑ p,∑ i,∑ j,∑ k,f p i j k)=∑ i,∑ j,∑ k,∑ p,f p i j k := by
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _
  rw [Finset.sum_comm]

private theorem cycle (f : I→I→I→ℂ) :
    (∑ k,∑ i,∑ j,f k i j)=∑ i,∑ j,∑ k,f k i j := by
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_comm]

private theorem expansion (c : I→I) (d : I→ℂ) (z : P→ℂ) (e : P→I→I→ℂ) (u v w : I→ℂ) (r : I) :
    (∑ p,pairing c d u (action z e p v)*action z e p w r)=
    ∑ i,∑ j,∑ k, u i*v j*w k*(∑ p,d (c i)*z p^2*e p (c i) j*e p r k) := by
  simp only [pairing,action,Finset.sum_mul,Finset.mul_sum]
  rw [move,cycle]
  repeat' (apply Finset.sum_congr rfl;intro _ _)
  ring

private theorem pick (c : I→I) (d u v w : I→ℂ) (r : I) :
    (∑ i,∑ j,∑ k,u i*v j*w k*(if r=i ∧ k=c j then d (c j) else 0))=u r*pairing c d v w := by
  simp only [ite_and,mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_ite_eq,pairing,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _;ring

private theorem pick' (c : I→I) (d u v w : I→ℂ) (r : I) :
    (∑ i,∑ j,∑ k,u i*v j*w k*(if r=j ∧ k=c i then d (c i) else 0))=v r*pairing c d u w := by
  calc _ = ∑ j,∑ i,∑ k,v j*u i*w k*(if r=j ∧ k=c i then d (c i) else 0) := by
        rw [Finset.sum_comm];simp only [mul_comm (u _) (v _)]
       _ = _ := pick c d v u w r

theorem contraction (c : I→I) (d : I→ℂ) (z : P→ℂ) (e : P→I→I→ℂ) (A : ℂ)
    (h : ∀ i j k r, (∑ p,d (c i)*z p^2*e p (c i) j*e p r k)=
        A*((if r=i ∧ k=c j then d (c j) else 0)-(if r=j ∧ k=c i then d (c i) else 0)))
    (u v w : I→ℂ) (r : I) :
    (∑ p,pairing c d u (action z e p v)*action z e p w r)=
      A*(pairing c d v w*u r-pairing c d u w*v r) := by
  rw [expansion];simp_rw [h]
  have rearr (i j k : I) (a b : ℂ) :
      u i*v j*w k*(A*(a-b))=A*(u i*v j*w k*a-u i*v j*w k*b) := by ring
  simp_rw [rearr,←Finset.mul_sum,Finset.sum_sub_distrib]
  rw [pick,pick'];ring
end AdS4CFT3.FierzTensor
