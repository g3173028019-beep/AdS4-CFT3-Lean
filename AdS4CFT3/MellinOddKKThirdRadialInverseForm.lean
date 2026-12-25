import AdS4CFT3.MellinOddKKThirdRadialObservationFormsR0X0
import AdS4CFT3.MellinOddKKThirdRadialObservationFormsR0X1
import AdS4CFT3.MellinOddKKThirdRadialObservationFormsR0X2
import AdS4CFT3.MellinOddKKThirdRadialObservationFormsR0X3
import AdS4CFT3.MellinOddKKThirdRadialObservationFormsR0X4
import AdS4CFT3.MellinOddKKThirdRadialObservationFormsR1X0
import AdS4CFT3.MellinOddKKThirdRadialObservationFormsR1X1
import AdS4CFT3.MellinOddKKThirdRadialObservationFormsR1X2
import AdS4CFT3.MellinOddKKThirdRadialObservationFormsR1X3
import AdS4CFT3.MellinOddKKThirdRadialObservationFormsR1X4
import AdS4CFT3.MellinOddKKThirdRadialObservationFormsR2X0
import AdS4CFT3.MellinOddKKThirdRadialObservationFormsR2X1
import AdS4CFT3.MellinOddKKThirdRadialObservationFormsR2X2
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Exact finite inverse of each intermediate depth-three original shell

The two intermediate even waves use only displacements 0..4.
Every required observation is the independently proved actual
rational expression; the original finite dual–kernel factor
and all radial coefficients remain in the result.
-/
namespace AdS4CFT3.MellinOddKKThirdRadialInverseForm
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKClosedCollinearInverse (scalar)
open MellinOddKKFiniteEnvelopeInverse (inverse)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
open MellinOddKKThirdRadialObservationForms (value)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
noncomputable section

theorem obs_exact {A:ℚ} (hA:1/2<A) (u r x:ℕ) (hu:3≤u)
    (R:r≤2) (X:x≤4) (R2:r=2→x≤2):
    observed (A+r) (2*u-2*r) (3-r) x=value A (2*u:ℕ) r x:=by
  have A0:0<A:=by linarith
  rw [MellinOddKKThirdRadialAngularForm.observation A0 u r x hu (by omega)]
  have J0:6≤2*u:=by omega
  interval_cases r
  · interval_cases x
    · exact MellinOddKKThirdRadialObservationFormsR0X0.exact hA J0
    · exact MellinOddKKThirdRadialObservationFormsR0X1.exact hA J0
    · exact MellinOddKKThirdRadialObservationFormsR0X2.exact hA J0
    · exact MellinOddKKThirdRadialObservationFormsR0X3.exact hA J0
    · exact MellinOddKKThirdRadialObservationFormsR0X4.exact hA J0
  · interval_cases x
    · exact MellinOddKKThirdRadialObservationFormsR1X0.exact hA J0
    · exact MellinOddKKThirdRadialObservationFormsR1X1.exact hA J0
    · exact MellinOddKKThirdRadialObservationFormsR1X2.exact hA J0
    · exact MellinOddKKThirdRadialObservationFormsR1X3.exact hA J0
    · exact MellinOddKKThirdRadialObservationFormsR1X4.exact hA J0
  · have T:x≤2:=R2 rfl
    interval_cases x
    · exact MellinOddKKThirdRadialObservationFormsR2X0.exact hA J0
    · exact MellinOddKKThirdRadialObservationFormsR2X1.exact hA J0
    · exact MellinOddKKThirdRadialObservationFormsR2X2.exact hA J0

def read (A:ℚ) (J r k:ℕ):ℚ:=
  let a:=A+J-3;let N:=6-2*k
  poch a N^2/((N.factorial:ℚ)*poch (2*a) (2*N-1))*
    ∑x∈range (N+1),(-1:ℚ)^(N-x)*(N.choose x:ℚ)*poch (2*a+x) (N-1)*
      value A J r x

theorem read_exact {A:ℚ} (hA:1/2<A) (u r k:ℕ) (hu:3≤u)
    (K:1≤k∧k≤2) (R:r≤k):
    readout (A+r) (2*u-2*r) (3-r) (2*(u-k))=read A (2*u) r k:=by
  let J:=2*u;let M:=J-2*r;let s:=J-6;let N:=6-2*k;let L:=2*(u-k)
  let a:=A+J-3
  have D:A+(r:ℚ)+((3-r:ℕ):ℚ)=A+3:=by rw [Nat.cast_sub (by omega:r≤3)];ring
  have S:M-2*(3-r)=s:=by unfold M s J;omega
  have E:L-s=N:=by unfold L s J N;omega
  have SP:(s:ℚ)=J-6:=by unfold s;rw [Nat.cast_sub (by unfold J;omega)];norm_num
  unfold readout inverse read
  dsimp only
  change (if L<M-2*(3-r) then 0 else if L-(M-2*(3-r))=0 then observed (A+r) M (3-r) 0 else
      scalar (A+r+↑(3-r)) (M-2*(3-r)) (L-(M-2*(3-r)))*
        ∑x∈range (L-(M-2*(3-r))+1),(-1:ℚ)^(L-(M-2*(3-r))-x)*
          ((L-(M-2*(3-r))).choose x:ℚ)*
          poch (2*(A+r+↑(3-r)+↑(M-2*(3-r)))+x) (L-(M-2*(3-r))-1)*
          observed (A+r) M (3-r) x)=_
  rw [D,S,ite_eq_right (by unfold L s J;omega),E,ite_eq_right (by unfold N;omega)]
  unfold scalar
  rw [SP,show A+3+((J:ℚ)-6)=a by unfold a;ring]
  congr 1
  apply sum_congr rfl;intro x hx
  have X:x≤N:=by have:=mem_range.mp hx;omega
  rw [obs_exact hA u r x hu (by omega) (by unfold N at X;omega)
    (fun T=>by unfold N at X;omega)]

def shell (A:ℚ) (J r k:ℕ):ℚ:=
  clipped A J 3*radialFactor A J 3 r*scaleFactor A J r*read A J r k

theorem shell_exact {A:ℚ} (hA:1/2<A) (u r k:ℕ) (hu:3≤u)
    (K:1≤k∧k≤2) (R:r≤k):
    clipped A (2*u) 3*radialFactor A (2*u) 3 r*scaleFactor A (2*u) r*
      readout (A+r) (2*u-2*r) (3-r) (2*(u-k))=shell A (2*u) r k:=by
  rw [read_exact hA u r k hu K R];rfl

#print axioms shell_exact
end
end AdS4CFT3.MellinOddKKThirdRadialInverseForm
