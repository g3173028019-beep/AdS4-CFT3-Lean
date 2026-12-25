import AdS4CFT3.MellinOddKKNearLowestWeightedRadialSum
import AdS4CFT3.MellinOddKKDoubleShiftedRadialSum
/-!
# The twice lowered radial weight and original three companions

After factoring the true third-lowest shell, the radial dependence
is the genuine degree-two half-integer factorial reduction and the
ratio of two adjacent complementary products. Two applications of
the established endpoint Pochhammer identity express the result
as the original balanced radial sum plus its first and second
contiguous companions, with no new long spin or radial sums.
-/
namespace AdS4CFT3.MellinOddKKThirdLowRadialWeight
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKLowestWaveBalancedRadialSum (term parameter)
open MellinOddKKNearLowestWeightedRadialSum (half_shift)
open MellinOddKKBetaReciprocalShiftRatios (endpoint)
noncomputable section

def weight (A:ℚ) (J d r:ℕ):ℚ:=
    let D:=((d-r:ℕ):ℚ)
    let u:=A+J+1/2-r
    D*(D-1)/((2*D-1)*(2*D-3))*((u-1/2)*(u+1/2)/(4*u*(u+1)))

theorem half_twice (e r:ℕ) (R:r≤e):
    ((e+2).choose r:ℚ)*poch (1/2) (e+2-r)*
      (((e+2-r:ℕ):ℚ)*(((e+2-r:ℕ):ℚ)-1)/
         ((2*((e+2-r:ℕ):ℚ)-1)*(2*((e+2-r:ℕ):ℚ)-3)))=
    ((e+2:ℕ):ℚ)*((e+1:ℕ):ℚ)*(e.choose r:ℚ)*poch (1/2) (e-r)/4:=by
  have X:=half_shift (e+1) r (by omega)
  have Y:=half_shift e r R
  rw [show e+1+1=e+2 by omega] at X
  have E:((e+2-r:ℕ):ℚ)=((e+1-r:ℕ):ℚ)+1:=by
    rw [show e+2-r=e+1-r+1 by omega,Nat.cast_add,Nat.cast_one]
  rw [E]
  calc
    _=(↑((e+2).choose r)*poch (1/2) (e+2-r)*
      ((↑(e+1-r)+1)/(2*(↑(e+1-r)+1)-1)))*
      (↑(e+1-r)/(2*(↑(e+1-r))-1)):=by
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring_nf
    _=_:=by
      rw [←E]
      calc
        _=(↑((e+2).choose r)*poch (1/2) (e+2-r)*↑(e+2-r)/(2*↑(e+2-r)-1))*
            (↑(e+1-r)/(2*↑(e+1-r)-1)):=by ring
        _=((e+2:ℕ):ℚ)/2*(↑((e+1).choose r)*poch (1/2) (e+1-r)*
            ↑(e+1-r)/(2*↑(e+1-r)-1)):=by rw [X];ring
        _=_:=by rw [Y];ring

theorem companion {t:ℚ} (r:ℕ) (T:0<t) (W:0<t-r):
    poch (t-r) r*((t-r-1/2)*(t-r+1/2)/(4*(t-r)*(t-r+1)))=
      (poch (t-r) r-poch (t-r+1) r/t+
        3*poch (t-r+2) r/(4*t*(t+1)))/4:=by
  have E:=endpoint (t-r) r
  have F:=endpoint (t-r+1) r
  rw [show t-(r:ℚ)+r=t by ring] at E
  rw [show t-(r:ℚ)+1+r=t+1 by ring,
    show t-(r:ℚ)+1+1=t-r+2 by ring] at F
  have Z:(t-r:ℚ)≠0:=W.ne'
  have Z1:(t-r+1:ℚ)≠0:=(by linarith:0<t-r+1).ne'
  have T0:t≠0:=T.ne'
  have T1:t+1≠0:=(by positivity:0<t+1).ne'
  have E':poch (t-r+1) r=poch (t-r) r*t/(t-r):=(eq_div_iff Z).2 E
  have F':poch (t-r+2) r=poch (t-r+1) r*(t+1)/(t-r+1):=(eq_div_iff Z1).2 F
  rw [F',E']
  field_simp [Z,Z1,T0,T1] <;> ring

theorem term_exact {A:ℚ} (hA:1/2<A) (J e r:ℕ) (H:2*(e+2)≤J) (R:r≤e):
    term A J (e+2) r*weight A J (e+2) r=
      ((e+2:ℕ):ℚ)*((e+1:ℕ):ℚ)*parameter J (e+2)*(parameter J (e+2)+1)/16*
      (term A J e r-MellinOddKKShiftedRadialSum.term A J e r/(A+J+1/2)+
        3*MellinOddKKDoubleShiftedRadialSum.term A J e r/(4*(A+J+1/2)*(A+J+3/2))) :=by
  let b:=parameter J (e+2);let t:=A+J+1/2
  have J0:(2:ℚ)*(e+2)≤J:=by exact_mod_cast H
  have R0:(r:ℚ)≤e:=by exact_mod_cast R
  have T:0<t:=by unfold t;positivity
  have W:0<t-r:=by unfold t;linarith
  have B:parameter J e=b+2:=by unfold b parameter;push_cast;ring
  have PS:poch b (e+2-r)=b*(b+1)*poch (b+2) (e-r):=by
    rw [show e+2-r=2+(e-r) by omega,MellinOddKKPrimaryFourLegFactor.append]
    have E:poch b 2=b*(b+1):=by norm_num [poch] <;> ring
    rw [E]
    norm_num
  have Q:=half_twice e r R
  have C:=companion r T W
  unfold term weight MellinOddKKShiftedRadialSum.term MellinOddKKDoubleShiftedRadialSum.term
  change ((e+2).choose r:ℚ)*poch (1/2) (e+2-r)*poch b (e+2-r)*poch (A-1/2) r*poch (t-r) r*
    ((((e+2-r:ℕ):ℚ)*(((e+2-r:ℕ):ℚ)-1)/((2*((e+2-r:ℕ):ℚ)-1)*(2*((e+2-r:ℕ):ℚ)-3)))*
      ((t-r-1/2)*(t-r+1/2)/(4*(t-r)*(t-r+1))))=_
  rw [PS,B,show A+(J:ℚ)+3/2-r=t-r+1 by unfold t;ring,
    show A+(J:ℚ)+5/2-r=t-r+2 by unfold t;ring]
  calc
    _=(((e+2).choose r:ℚ)*poch (1/2) (e+2-r)*
      ((((e+2-r:ℕ):ℚ)*(((e+2-r:ℕ):ℚ)-1)/((2*((e+2-r:ℕ):ℚ)-1)*(2*((e+2-r:ℕ):ℚ)-3)))))*
      (b*(b+1)*poch (b+2) (e-r)*poch (A-1/2) r)*
      (poch (t-r) r*((t-r-1/2)*(t-r+1/2)/(4*(t-r)*(t-r+1)))):=by ring
    _=_:=by
      rw [Q,C,show A+(J:ℚ)+3/2=t+1 by unfold t;ring]
      change _=((e+2:ℕ):ℚ)*((e+1:ℕ):ℚ)*b*(b+1)/16*
        ((e.choose r:ℚ)*poch (1/2) (e-r)*poch (b+2) (e-r)*poch (A-1/2) r*poch (t-r) r-
          ((e.choose r:ℚ)*poch (1/2) (e-r)*poch (b+2) (e-r)*poch (A-1/2) r*poch (t-r+1) r)/t+
          3*((e.choose r:ℚ)*poch (1/2) (e-r)*poch (b+2) (e-r)*poch (A-1/2) r*poch (t-r+2) r)/(4*t*(t+1)))
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

#print axioms term_exact
end
end AdS4CFT3.MellinOddKKThirdLowRadialWeight
