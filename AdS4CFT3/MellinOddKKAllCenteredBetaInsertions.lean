import AdS4CFT3.MellinOddKKWeightedBetaOddShift
import AdS4CFT3.MellinOddKKAllContiguousBeta
/-!
# Arbitrary centered insertion in the actual two-beta angular difference

Rather than independently evaluating each higher centered
moment, shifting the second symmetric beta parameter by one
gives its two-power insertion exactly. Iterating the genuine
identity yields a finite h+1 binomial sum with short rising
coefficients. Its two base insertions (zero and one) are the
previously proved reciprocal-Vandermonde angular formulae.
-/
namespace AdS4CFT3.MellinOddKKAllCenteredBetaInsertions
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKContiguousTerminatingBeta (first)
open MellinOddKKWeightedCenteredDifference (central centeredWeighted)
noncomputable section

theorem central_step {v:ℚ} (hv:0<v) (m:ℕ):
    central v (m+2)=central v m-v/(v+1/2)*central (v+1) m:=by
  by_cases E:m%2=0
  · have F:(m+2)%2=0:=by omega
    unfold central
    rw [if_pos E,if_pos E,if_pos F,show (m+2)/2=m/2+1 by omega]
    let e:=m/2
    let y:=v+1/2
    have hy:0<y:=by unfold y;positivity
    have H:poch y (e+1)=y*poch (y+1) e:=first y e
    have G:poch y (e+1)=(y+(e:ℚ))*poch y e:=rfl
    have Y:poch y e≠0:=(positive hy _).ne'
    have Z:poch (y+1) e≠0:=(positive (by positivity) _).ne'
    have T:poch y (e+1)≠0:=(positive hy _).ne'
    have Q:0<y+(e:ℚ):=by positivity
    rw [show v+1+1/2=y+1 by unfold y;ring]
    change poch (1/2) (e+1)/poch y (e+1)=
      poch (1/2) e/poch y e-v/y*(poch (1/2) e/poch (y+1) e)
    rw [show poch (1/2) (e+1)=(1/2+(e:ℚ))*poch (1/2) e by rfl]
    calc
      _=poch (1/2) e*(y+(e:ℚ)-v)/poch y (e+1):=by unfold y;ring
      _=poch (1/2) e*(y+(e:ℚ))/poch y (e+1)-
          poch (1/2) e*v/poch y (e+1):=by ring
      _=_:=by
        nth_rw 1 [G]
        rw [H]
        field_simp [Y,Z,hy.ne',Q.ne'] <;> ring
  · simp [central,E,show (m+2)%2≠0 by omega]

theorem weighted_step {v:ℚ} (hv:0<v) (u:ℚ) (n b:ℕ):
    centeredWeighted u v n (b+2)=centeredWeighted u v n b-
      v/(v+1/2)*centeredWeighted u (v+1) n b:=by
  let F (z:ℚ) (t k:ℕ):ℚ:=(-1:ℚ)^(n-k)*(n.choose k:ℚ)*central u k*central z (n-k+t)
  change (1/2:ℚ)^n*(∑k∈range (n+1),F v (b+2) k)=
    (1/2:ℚ)^n*(∑k∈range (n+1),F v b k)-
      v/(v+1/2)*((1/2:ℚ)^n*(∑k∈range (n+1),F (v+1) b k))
  rw [show v/(v+1/2)*((1/2:ℚ)^n*(∑k∈range (n+1),F (v+1) b k))=
    (1/2:ℚ)^n*(v/(v+1/2)*(∑k∈range (n+1),F (v+1) b k)) by ring,←mul_sub]
  congr 1
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  unfold F
  rw [show n-k+(b+2)=(n-k+b)+2 by omega,central_step hv]
  ring

def shiftFactor (v:ℚ) (j:ℕ):ℚ:=(-1:ℚ)^j*poch v j/poch (v+1/2) j

theorem factor_zero (v:ℚ):shiftFactor v 0=1:=by simp [shiftFactor,poch]

theorem factor_succ (v:ℚ) (j:ℕ):
    shiftFactor v (j+1)=(-v/(v+1/2))*shiftFactor (v+1) j:=by
  unfold shiftFactor
  rw [first,first,pow_succ,show v+1/2+1=v+1+1/2 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem all_insertions (u:ℚ) {v:ℚ} (hv:0<v) (n b h:ℕ):
    centeredWeighted u v n (b+2*h)=
      ∑j∈range (h+1),(h.choose j:ℚ)*shiftFactor v j*centeredWeighted u (v+j) n b:=by
  induction h generalizing v with
  | zero=>simp [factor_zero]
  | succ h IH=>
    rw [show b+2*(h+1)=b+2*h+2 by omega,weighted_step hv,
      IH hv,IH (by positivity:0<v+1)]
    symm
    let T (j:ℕ):ℚ:=shiftFactor v j*centeredWeighted u (v+j) n b
    simp_rw [mul_assoc]
    change (∑j∈range (h+2),((h+1).choose j:ℚ)*T j)=_
    rw [Finset.sum_choose_succ_mul (fun j _=>T j) h]
    rw [sub_eq_add_neg]
    congr 1
    rw [mul_sum,←sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    unfold T
    rw [factor_succ]
    push_cast
    rw [show v+((j:ℚ)+1)=v+1+j by ring]
    ring

#print axioms central_step
#print axioms all_insertions
end
end AdS4CFT3.MellinOddKKAllCenteredBetaInsertions
