import AdS4CFT3.MellinOddKKShiftedRadialSum
import AdS4CFT3.MellinOddKKBetaReciprocalShiftRatios
/-!
# Exact weighted radial sum in the next-lowest physical even wave

The ratio of the two lowest physical shell waves has one
depth-dependent factor D/(2D−1) and one shifted companion
factor (A+J−r)/(2(A+J−r)+1). Multiplication by the original
lowest-wave radial term lowers the finite degree by one.
The shifted companion splits into the true balanced sum and
the previously proved contiguous companion sum, with exact
normalization and original binomial support.
-/
namespace AdS4CFT3.MellinOddKKNearLowestWeightedRadialSum
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKLowestWaveBalancedRadialSum (term parameter)
noncomputable section

def weight (A:ℚ) (J d r:ℕ):ℚ:=
  ((d-r:ℕ):ℚ)/(2*((d-r:ℕ):ℚ)-1)*(A+J-r)/(2*(A+J-r)+1)

theorem half_shift (e r:ℕ) (R:r≤e):
    ((e+1).choose r:ℚ)*poch (1/2) (e+1-r)*
      ((e+1-r:ℕ):ℚ)/(2*((e+1-r:ℕ):ℚ)-1)=
      (e+1:ℕ)*(e.choose r:ℚ)*poch (1/2) (e-r)/2:=by
  have T:=Nat.choose_mul_succ_eq e r
  have C:((e.choose r:ℚ)*((e+1:ℕ):ℚ))=
    ((e+1).choose r:ℚ)*((e+1-r:ℕ):ℚ):=by exact_mod_cast T
  rw [show e+1-r=(e-r)+1 by omega] at C ⊢
  rw [show poch (1/2) (e-r+1)=(1/2+((e-r:ℕ):ℚ))*poch (1/2) (e-r) by rfl]
  push_cast at C ⊢
  have Z:2*(((e-r:ℕ):ℚ)+1)-1≠0:=by linarith [Nat.cast_nonneg (α:=ℚ) (e-r)]
  field_simp [Z]
  linear_combination -((1/2+((e-r:ℕ):ℚ))*poch (1/2) (e-r))*C*2

theorem companion {t:ℚ} (r:ℕ) (T:0<t) (W:0<t-r):
    poch (t-r) r*(t-r-1/2)/(2*(t-r))=
      (t*poch (t-r) r-1/2*poch (t-r+1) r)/(2*t):=by
  have E:=MellinOddKKBetaReciprocalShiftRatios.endpoint (t-r) r
  rw [show t-(r:ℚ)+r=t by ring] at E
  have V:t-(r:ℚ)≠0:=W.ne'
  have T0:t≠0:=T.ne'
  field_simp [V,T0]
  linear_combination E

theorem term_exact {A:ℚ} (hA:1/2<A) (J e r:ℕ) (H:2*(e+1)≤J) (R:r≤e):
    term A J (e+1) r*weight A J (e+1) r=
      ((e+1:ℕ):ℚ)*parameter J (e+1)/(4*(A+J+1/2))*
        ((A+J+1/2)*term A J e r-
          1/2*MellinOddKKShiftedRadialSum.term A J e r):=by
  let b:=parameter J (e+1);let t:=A+J+1/2
  have J0:(2:ℚ)*(e+1)≤J:=by exact_mod_cast H
  have R0:(r:ℚ)≤e:=by exact_mod_cast R
  have t0:0<t:=by unfold t;positivity
  have T0:0<t-r:=by unfold t;linarith
  have HS:=half_shift e r R
  have PS:poch b (e+1-r)=b*poch (b+1) (e-r):=by
    rw [show e+1-r=(e-r)+1 by omega,MellinOddKKContiguousTerminatingBeta.first]
  have P0:parameter J e=b+1:=by unfold b parameter;push_cast;ring
  have CT:=companion r t0 T0
  unfold term weight MellinOddKKShiftedRadialSum.term
  change ((e+1).choose r:ℚ)*poch (1/2) (e+1-r)*poch b (e+1-r)*
      poch (A-1/2) r*poch (t-r) r*
      (((e+1-r:ℕ):ℚ)/(2*((e+1-r:ℕ):ℚ)-1)*(A+J-r)/(2*(A+J-r)+1))=_
  have E:A+(J:ℚ)-r=t-r-1/2:=by unfold t;ring
  have F:2*(t-r-1/2)+1=2*(t-r):=by ring
  rw [E,F,PS,P0]
  have Q:A+(J:ℚ)+3/2-r=t-r+1:=by unfold t;ring
  rw [Q]
  calc
    _=(((e+1).choose r:ℚ)*poch (1/2) (e+1-r)*
        ((e+1-r:ℕ):ℚ)/(2*((e+1-r:ℕ):ℚ)-1))*
        (b*poch (b+1) (e-r)*poch (A-1/2) r)*
        (poch (t-r) r*(t-r-1/2)/(2*(t-r))):=by ring
    _=_:=by
      rw [HS,CT]
      change _=((e+1:ℕ):ℚ)*b/(4*t)*
        (t*((e.choose r:ℚ)*poch (1/2) (e-r)*poch (b+1) (e-r)*poch (A-1/2) r*poch (t-r) r)-
          1/2*((e.choose r:ℚ)*poch (1/2) (e-r)*poch (b+1) (e-r)*poch (A-1/2) r*poch (t-r+1) r))
      field_simp [t0.ne'] <;> ring

def balanced (A:ℚ) (J e:ℕ):ℚ:=
  poch A e*poch (A+J-e) e

def shifted (A:ℚ) (J e:ℕ):ℚ:=
  poch (1/2) e*poch (parameter J e) e*MellinOddKKPhysicalContiguousRadialRatio.shiftedRatio A J e

def closed (A:ℚ) (J e:ℕ):ℚ:=
  ((e+1:ℕ):ℚ)*parameter J (e+1)/(4*(A+J+1/2))*
    ((A+J+1/2)*balanced A J e-1/2*shifted A J e)

theorem exact {A:ℚ} (hA:1/2<A) (J e:ℕ) (H:2*(e+1)≤J):
    (∑r∈range (e+1),term A J (e+1) r*weight A J (e+1) r)=closed A J e:=by
  rw [sum_congr rfl (fun r hr=>term_exact hA J e r H (by have:=mem_range.mp hr;omega))]
  rw [←mul_sum,sum_sub_distrib,←mul_sum,←mul_sum,
    MellinOddKKLowestWaveBalancedRadialSum.exact hA J e (by omega),
    MellinOddKKShiftedRadialSum.exact hA J e (by omega)]
  rfl

#print axioms exact
end
end AdS4CFT3.MellinOddKKNearLowestWeightedRadialSum
