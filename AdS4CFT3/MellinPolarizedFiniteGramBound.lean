import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-!
# Exact two-coupling Gram determinant as resolved charge-pair squares

For finite positive spectral weights the determinant of the
two-column weighted Gram is exactly half the sum of all ordered
channel-pair exterior-product squares. Therefore any two genuine
physical independent charge channels give a quantitative lower
bound on its Schur remainder, without assuming an optical match
to an independently calculated bulk loop.
-/
namespace AdS4CFT3.MellinPolarizedFiniteGramBound
open Finset
noncomputable section
variable {ι:Type*}

def determinant (s:Finset ι) (w a b:ι→ℚ):ℚ:=
  (∑i∈s,w i*a i^2)*(∑i∈s,w i*b i^2)-(∑i∈s,w i*a i*b i)^2

def pair (w a b:ι→ℚ) (i j:ι):ℚ:=w i*w j*(a i*b j-a j*b i)^2

theorem identity (s:Finset ι) (w a b:ι→ℚ):
    2*determinant s w a b=∑i∈s,∑j∈s,pair w a b i j:=by
  have A:(∑i∈s,∑j∈s,w i*w j*a i^2*b j^2)=
      (∑i∈s,w i*a i^2)*(∑j∈s,w j*b j^2):=by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have B:(∑i∈s,∑j∈s,w i*w j*a j^2*b i^2)=
      (∑i∈s,w i*a i^2)*(∑j∈s,w j*b j^2):=by
    rw [sum_comm]
    rw [←A]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have C:(∑i∈s,∑j∈s,w i*w j*a i*b i*a j*b j)=
      (∑i∈s,w i*a i*b i)^2:=by
    rw [pow_two,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  calc
    _=(∑i∈s,∑j∈s,w i*w j*a i^2*b j^2)+
      (∑i∈s,∑j∈s,w i*w j*a j^2*b i^2)-
      2*(∑i∈s,∑j∈s,w i*w j*a i*b i*a j*b j):=by
        rw [A,B,C];unfold determinant;ring
    _=_:=by
      rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      unfold pair;ring

theorem pair_bound (s:Finset ι) (w a b:ι→ℚ)
    (W:∀i∈s,0≤w i) {i j:ι} (I:i∈s) (J:j∈s):
    pair w a b i j/2≤determinant s w a b:=by
  have P:∀i∈s,∀j∈s,0≤pair w a b i j:=by
    intro i hi j hj
    unfold pair
    positivity [W i hi,W j hj]
  have L:pair w a b i j≤∑k∈s,pair w a b i k:=
    single_le_sum (P i I) J
  have R:(∑k∈s,pair w a b i k)≤∑l∈s,∑k∈s,pair w a b l k:=
    single_le_sum (fun k hk=>sum_nonneg (P k hk)) I
  have D:=identity s w a b
  linarith [L.trans R]

#print axioms pair_bound
end
end AdS4CFT3.MellinPolarizedFiniteGramBound
