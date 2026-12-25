import AdS4CFT3.MellinOddRROddSevenBarnesCrossing
import AdS4CFT3.MellinOddKKBalancedBetaAdmissible
/-!
# Crossing parity of the actual current finite collinear projector

Instead of restoring the historical large Einstein closure,
derive the exact parity on the current physical dual/project
using the already verified signed beta Vandermonde identity.
This closes the explicit historical parity premise for the
first odd RR shell with the current actual finite kernel.
-/
namespace AdS4CFT3.MellinOddRROddSevenActualParity
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKClosedCollinearInverse (dual)
open MellinOddKKClosedCollinearProjection (project)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive reflected)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddRROddSevenCollinearInverse (sign)
open MellinOddRROddSevenBarnesCrossing (w act ParityInput)
noncomputable section

theorem chu {a:ℚ} (ha:0<a) (d:ℚ) (m:ℕ):
    ∑i∈range (m+1),(-1:ℚ)^i*(m.choose i:ℚ)*poch d i/poch a i=
      poch (a-d) m/poch a m:=by
  have H:=MellinOddKKBalancedBetaAdmissible.alternating (u:=d) (v:=a-d) m
    (by rw [show d+(a-d)=a by ring];exact (positive ha _).ne')
  simp only [B,poch,Nat.add_zero,Nat.zero_add,mul_one,one_mul,show d+(a-d)=a by ring] at H
  rw [←H]
  apply sum_congr rfl
  intro i hi
  ring

theorem local_term (k m i:ℕ) (I:i≤m):
    dual (7/2) (k+i) (k+m)*(poch (7/2+k) i/(i.factorial:ℚ))=
      dual (7/2) k (k+m)*((-1:ℚ)^i*(m.choose i:ℚ)*
        poch (2*((7/2:ℚ)+k)+m-1) i/poch ((7/2:ℚ)+k) i):=by
  let A:ℚ:=7/2+k
  let D:ℚ:=2*A+m-1
  have HA:0<A:=by unfold A;positivity
  have HD:0<D:=by unfold D A;linarith [Nat.cast_nonneg (α:=ℚ) k,Nat.cast_nonneg (α:=ℚ) m]
  have P:=append A i (m-i)
  rw [Nat.add_sub_of_le I] at P
  have Q:=append D i (m-i)
  rw [Nat.add_sub_of_le I] at Q
  have C:((m.choose i:ℕ):ℚ)*(i.factorial:ℚ)*((m-i).factorial:ℚ)=m.factorial:=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial I
  have C2:(m.choose i:ℚ)=m.factorial/((i.factorial:ℚ)*(m-i).factorial):=
    (eq_div_iff (by positivity)).mpr (by linear_combination C)
  unfold dual
  rw [if_pos (by omega),if_pos (by omega),show k+m-(k+i)=m-i by omega,
    show k+m-k=m by omega,sign m i I,C2]
  push_cast
  rw [show (7/2:ℚ)+(k+i)=A+i by unfold A;ring,
    show 2*(7/2:ℚ)+(k+i)+(k+m)-1=D+i by unfold D A;ring,
    show 2*(7/2:ℚ)+k+(k+m)-1=D by unfold D A;ring]
  change (-1:ℚ)^m*(-1:ℚ)^i*poch (A+i) (m-i)^2/
      (((m-i).factorial:ℚ)*poch (D+i) (m-i))*(poch A i/i.factorial)=
    (-1:ℚ)^m*poch A m^2/((m.factorial:ℚ)*poch D m)*
      ((-1:ℚ)^i*(m.factorial/((i.factorial:ℚ)*(m-i).factorial))*poch D i/poch A i)
  rw [P,Q]
  field_simp [show poch A i≠0 from (positive HA _).ne',
    show poch D i≠0 from (positive HD _).ne',
    show poch (D+i) (m-i)≠0 from (positive (by positivity) _).ne'] <;> ring

theorem inner (k m:ℕ):
    (∑i∈range (m+1),dual (7/2) (k+i) (k+m)*w (k+i) k)=
      (-1:ℚ)^(k+m)*dual (7/2) k (k+m):=by
  let A:ℚ:=7/2+k
  let D:ℚ:=2*A+m-1
  have HA:0<A:=by unfold A;positivity
  have V (i:ℕ)(hi:i∈range (m+1)):
    dual (7/2) (k+i) (k+m)*w (k+i) k=
      ((-1:ℚ)^k*dual (7/2) k (k+m))*
      ((-1:ℚ)^i*(m.choose i:ℚ)*poch D i/poch A i):=by
    unfold w
    rw [show k+i-k=i by omega]
    have T:=local_term k m i (by have:=mem_range.mp hi;omega)
    change _=_*_
    linear_combination (-1:ℚ)^k*T
  rw [sum_congr rfl V,←mul_sum,chu HA D m,show A-D=1-A-m by unfold D;ring,reflected]
  field_simp [(positive HA _).ne']
  rw [pow_add]
  ring

private theorem triangular_reindex (F:ℕ→ℕ→ℚ) (l:ℕ):
    (∑n∈range (l+1),∑k∈range (n+1),F n k)=
      ∑k∈range (l+1),∑i∈range (l-k+1),F (k+i) k:=by
  induction l with
  | zero=>simp
  | succ l ih=>
    rw [sum_range_succ,ih]
    symm
    calc
      _=(∑k∈range (l+1),((∑i∈range (l-k+1),F (k+i) k)+F (l+1) k))+F (l+1) (l+1):=by
        rw [sum_range_succ];congr 1
        · apply sum_congr rfl;intro k hk
          rw [show l+1-k+1=(l-k+1)+1 by have:=mem_range.mp hk;omega,sum_range_succ,
            show k+(l-k+1)=l+1 by have:=mem_range.mp hk;omega]
        · simp
      _=_:=by rw [sum_add_distrib,sum_range_succ (fun k=>F (l+1) k) (l+1)];ac_rfl

theorem actual :ParityInput:=by
  intro v l
  unfold act project
  simp only [mul_sum]
  rw [triangular_reindex (fun n k=>dual (7/2) n l*(w n k*v k))]
  apply sum_congr rfl;intro k hk
  have L:k≤l:=by have:=mem_range.mp hk;omega
  have H:=inner k (l-k)
  rw [Nat.add_sub_of_le L] at H
  simp only [←mul_assoc,←sum_mul,H]

#print axioms actual
end
end AdS4CFT3.MellinOddRROddSevenActualParity
