import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR0X0
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR0X1
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR0X2
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR0X3
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR0X4
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR0X5
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR0X6
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR1X0
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR1X1
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR1X2
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR1X3
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR1X4
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR1X5
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR1X6
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR2X0
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR2X1
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR2X2
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR2X3
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR2X4
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Actual charge-three fourth-depth intermediate finite inverse

All required observations are the original marked physical
coefficients verified for regular spins J≥8. The common
rising product in the inverse summand cancels exactly, leaving
only the short denominator of length 8−2r−N+1. This uses the
actual Pochhammer data, rather than a numerical spin table.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreeInverseData
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
open MellinOddKKClosedCollinearInverse (scalar)
open MellinOddKKFiniteEnvelopeInverse (inverse)
noncomputable section

def obsNum (J:ℚ):ℕ→ℕ→ℚ
  | 0,0=>MellinOddKKFourthRadialChargeThreeObservationR0X0.numerator J
  | 0,1=>MellinOddKKFourthRadialChargeThreeObservationR0X1.numerator J
  | 0,2=>MellinOddKKFourthRadialChargeThreeObservationR0X2.numerator J
  | 0,3=>MellinOddKKFourthRadialChargeThreeObservationR0X3.numerator J
  | 0,4=>MellinOddKKFourthRadialChargeThreeObservationR0X4.numerator J
  | 0,5=>MellinOddKKFourthRadialChargeThreeObservationR0X5.numerator J
  | 0,6=>MellinOddKKFourthRadialChargeThreeObservationR0X6.numerator J
  | 1,0=>MellinOddKKFourthRadialChargeThreeObservationR1X0.numerator J
  | 1,1=>MellinOddKKFourthRadialChargeThreeObservationR1X1.numerator J
  | 1,2=>MellinOddKKFourthRadialChargeThreeObservationR1X2.numerator J
  | 1,3=>MellinOddKKFourthRadialChargeThreeObservationR1X3.numerator J
  | 1,4=>MellinOddKKFourthRadialChargeThreeObservationR1X4.numerator J
  | 1,5=>MellinOddKKFourthRadialChargeThreeObservationR1X5.numerator J
  | 1,6=>MellinOddKKFourthRadialChargeThreeObservationR1X6.numerator J
  | 2,0=>MellinOddKKFourthRadialChargeThreeObservationR2X0.numerator J
  | 2,1=>MellinOddKKFourthRadialChargeThreeObservationR2X1.numerator J
  | 2,2=>MellinOddKKFourthRadialChargeThreeObservationR2X2.numerator J
  | 2,3=>MellinOddKKFourthRadialChargeThreeObservationR2X3.numerator J
  | 2,4=>MellinOddKKFourthRadialChargeThreeObservationR2X4.numerator J
  | _,_=>0

theorem obs_exact (u r x:ℕ) (hu:4≤u)
    (R:r≤2) (X:x≤6) (R2:r=2→x≤4):
    observed ((7/2:ℚ)+r) (2*u-2*r) (4-r) x=
      obsNum (2*u:ℕ) r x/poch (2*(7/2+(2*u:ℕ)-4)+x) (8-2*r):=by
  interval_cases r
  · interval_cases x
    · convert MellinOddKKFourthRadialChargeThreeObservationR0X0.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeThreeObservationR0X1.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeThreeObservationR0X2.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeThreeObservationR0X3.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeThreeObservationR0X4.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeThreeObservationR0X5.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeThreeObservationR0X6.actual u hu using 1 <;> norm_num [obsNum]
  · interval_cases x
    · convert MellinOddKKFourthRadialChargeThreeObservationR1X0.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeThreeObservationR1X1.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeThreeObservationR1X2.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeThreeObservationR1X3.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeThreeObservationR1X4.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeThreeObservationR1X5.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeThreeObservationR1X6.actual u hu using 1 <;> norm_num [obsNum]
  · have T:x≤4:=R2 rfl
    interval_cases x
    · convert MellinOddKKFourthRadialChargeThreeObservationR2X0.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeThreeObservationR2X1.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeThreeObservationR2X2.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeThreeObservationR2X3.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeThreeObservationR2X4.actual u hu using 1 <;> norm_num [obsNum]

def shortTerm (J:ℚ) (r N x:ℕ):ℚ:=
    (-1:ℚ)^(N-x)*(N.choose x:ℚ)*obsNum J r x/
      poch (2*(7/2+J-4)+x+(N-1:ℕ)) ((8-2*r)-(N-1))

def read (J:ℚ) (r k:ℕ):ℚ:=
  let a:=7/2+J-4
  let N:=8-2*k
  poch a N^2/((N.factorial:ℚ)*poch (2*a) (2*N-1))*
    ∑x∈range (N+1),shortTerm J r N x

theorem cancel_ladder {a:ℚ} (H:0<a) (d N:ℕ) (HN:N-1≤d) (v:ℚ):
    poch a (N-1)*(v/poch a d)=v/poch (a+(N-1:ℕ)) (d-(N-1)):=by
  have P:poch a (N-1)≠0:=(positive H _).ne'
  have D:poch a d=poch a (N-1)*poch (a+(N-1:ℕ)) (d-(N-1)):=by
    rw [←append,show N-1+(d-(N-1))=d by omega]
  rw [D]
  simp only [div_eq_mul_inv,mul_inv_rev]
  calc
    _=(poch a (N-1)*(poch a (N-1))⁻¹)*(v*(poch (a+(N-1:ℕ)) (d-(N-1)))⁻¹):=by ring
    _=_:=by rw [mul_inv_cancel₀ P,one_mul]

theorem read_exact (u r k:ℕ) (hu:4≤u) (K:1≤k∧k≤2) (R:r≤k):
    readout ((7/2:ℚ)+r) (2*u-2*r) (4-r) (2*(u-k))=read (2*u:ℕ) r k:=by
  let J:=2*u;let M:=J-2*r;let s:=J-8;let N:=8-2*k;let L:=2*(u-k)
  let a:ℚ:=7/2+J-4
  have D:(7/2:ℚ)+(r:ℚ)+((4-r:ℕ):ℚ)=7/2+4:=by rw [Nat.cast_sub (by omega:r≤4)];ring
  have S:M-2*(4-r)=s:=by unfold M s J;omega
  have E:L-s=N:=by unfold L s J N;omega
  have SP:(s:ℚ)=J-8:=by unfold s;rw [Nat.cast_sub (by unfold J;omega)];norm_num
  unfold readout inverse read
  dsimp only
  change (if L<M-2*(4-r) then 0 else if L-(M-2*(4-r))=0 then observed (7/2+r) M (4-r) 0 else
      scalar (7/2+(r:ℚ)+↑(4-r)) (M-2*(4-r)) (L-(M-2*(4-r)))* 
        ∑x∈range (L-(M-2*(4-r))+1),(-1:ℚ)^(L-(M-2*(4-r))-x)*
          ((L-(M-2*(4-r))).choose x:ℚ)*
          poch (2*(7/2+(r:ℚ)+↑(4-r)+↑(M-2*(4-r)))+x) (L-(M-2*(4-r))-1)*
          observed (7/2+r) M (4-r) x)=_
  rw [D,S,ite_eq_right (by unfold L s J;omega),E,ite_eq_right (by unfold N;omega)]
  unfold scalar
  rw [SP,show (7/2:ℚ)+4+((J:ℚ)-8)=a by unfold a;ring]
  congr 1
  apply sum_congr rfl
  intro x hx
  have X:x≤N:=by have:=mem_range.mp hx;omega
  rw [obs_exact u r x hu (by omega) (by unfold N at X;omega)
    (fun T=>by unfold N at X;omega)]
  unfold shortTerm
  have A0:0<2*a+(x:ℚ):=by
    unfold a J
    have U:(4:ℚ)≤u:=by exact_mod_cast hu
    push_cast
    linarith [Nat.cast_nonneg (α:=ℚ) x]
  change (-1:ℚ)^(N-x)*(N.choose x:ℚ)*poch (2*a+x) (N-1)*
      (obsNum J r x/poch (2*a+x) (8-2*r))=_
  rw [mul_assoc, cancel_ladder A0 (8-2*r) N (by unfold N;omega)]
  ring

#print axioms read_exact
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreeInverseData
