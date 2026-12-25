import AdS4CFT3.MellinOddKKSecondRadialAngularForm
import AdS4CFT3.MellinOddKKDepthNormalizedColumn
/-!
# Complete rational normalized observation of the second-depth block

At J≥4 the three original radial shells carry explicit absolute
N₂ and relative R₁,R₂ factors. Combining these with the exact
quartic marked polynomial gives a depth-two rational readout at
every integer Taylor displacement. The three even waves must
still be extracted from this actual observation, rather than
from the previous finite second-inward candidate table.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialObservation
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKGeneralRadialEnvelopeFactor (closed)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKDepthNormalizedColumn (observation)
open MellinOddKKSecondRadialAngularForm (form)
noncomputable section

def N (A J:ℚ):ℚ:=
  8*A^2*(A+1)^2*(2*A+2*J-3)*(2*A+2*J-1)/
    ((A+J-2)*(A+J-1)*(4*A+2*J-1)*(4*A+2*J+1))

def R1 (A J:ℚ):ℚ:=
  -J*(2*A-1)*(J-1)*(4*A+2*J+1)/(4*A^3*(2*J-1))

def R2 (A J:ℚ):ℚ:=
  J*(2*A-1)*(2*A+1)*(J-3)*(J-2)*(J-1)*(4*A+2*J-1)*(4*A+2*J+1)/
    (64*A^3*(A+1)^3*(2*J-3)*(2*J-1))

theorem norm_exact {A:ℚ} (hA:1/2<A) {J:ℕ} (hJ:4≤J):
    clipped A J 2=N A J:=by
  unfold clipped
  rw [ite_eq_left (by omega)]
  unfold closed N
  norm_num only [poch,Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    Nat.cast_sub hJ,Nat.reduceMul,add_zero,mul_one]
  have A0:0<A:=by linarith
  have J0:(4:ℚ)≤J:=by exact_mod_cast hJ
  have e1:4*A+2*J-1≠0:=by linarith
  have e2:4*A+2*J+1≠0:=by linarith
  have e3:A+J-2≠0:=by linarith
  have e4:A+J-1≠0:=by linarith
  field_simp [e1,e2,e3,e4] <;> ring_nf
  have F:-1+A*4+(J:ℚ)*2≠0:=by linarith
  have G:-1+A*(J:ℚ)*16+A^2*16+(J:ℚ)^2*4≠0:=by
    rw [show -1+A*(J:ℚ)*16+A^2*16+(J:ℚ)^2*4=(4*A+2*J-1)*(4*A+2*J+1) by ring]
    exact mul_ne_zero e1 e2
  field_simp [F,G] <;> ring

theorem rzero (A:ℚ) (J:ℕ):radialFactor A J 2 0*scaleFactor A J 0=1:=by
  norm_num [radialFactor,scaleFactor,poch]

theorem rone {A:ℚ} (hA:1/2<A) {J:ℕ} (hJ:4≤J):
    radialFactor A J 2 1*scaleFactor A J 1=R1 A J:=by
  unfold radialFactor scaleFactor R1
  norm_num [poch,Nat.descFactorial_succ]
  rw [Nat.cast_sub (by omega:1≤J)]
  have A0:0<A:=by linarith
  have J0:(4:ℚ)≤J:=by exact_mod_cast hJ
  have e1:(J:ℚ)-1/2≠0:=by linarith
  have e2:2*(J:ℚ)-1≠0:=by linarith
  field_simp [e1,e2] <;> ring_nf
  have F:-1+(J:ℚ)*2≠0:=by linarith
  field_simp [F] <;> ring

theorem rtwo {A:ℚ} (hA:1/2<A) {J:ℕ} (hJ:4≤J):
    radialFactor A J 2 2*scaleFactor A J 2=R2 A J:=by
  unfold radialFactor scaleFactor R2
  norm_num [poch,Nat.descFactorial_succ]
  rw [Nat.cast_sub (by omega:3≤J),Nat.cast_sub (by omega:2≤J),Nat.cast_sub (by omega:1≤J)]
  have A0:0<A:=by linarith
  have J0:(4:ℚ)≤J:=by exact_mod_cast hJ
  have e1:(J:ℚ)-1/2≠0:=by linarith
  have e2:(J:ℚ)-3/2≠0:=by linarith
  have e3:2*(J:ℚ)-1≠0:=by linarith
  have e4:2*(J:ℚ)-3≠0:=by linarith
  field_simp [e1,e2,e3,e4] <;> ring_nf
  have F:3-(J:ℚ)*8+(J:ℚ)^2*4≠0:=by
    rw [show 3-(J:ℚ)*8+(J:ℚ)^2*4=(2*(J:ℚ)-3)*(2*J-1) by ring]
    exact mul_ne_zero e4 e3
  field_simp [F] <;> ring

theorem actual {A:ℚ} (hA:1/2<A) (u x:ℕ) (hu:2≤u):
    let J:=2*u
    observation A J 2 x=
      N A J*(form A J 0 x+R1 A J*form A J 1 x+R2 A J*form A J 2 x)/
        poch (2*(A+J-2)+x) 4:=by
  let J:=2*u
  have J0:4≤J:=by unfold J;omega
  have A0:0<A:=by linarith
  change observation A J 2 x=_
  unfold observation
  rw [norm_exact hA J0,min_eq_left (by omega:2≤J/2)]
  simp only [show 2+1=3 by decide,sum_range_succ,sum_range_zero,zero_add,
    rzero,rone hA J0,rtwo hA J0,one_mul]
  have F0:=MellinOddKKSecondRadialAngularForm.actual A0 u 0 x hu (by decide)
  have F1:=MellinOddKKSecondRadialAngularForm.actual A0 u 1 x hu (by decide)
  have F2:=MellinOddKKSecondRadialAngularForm.actual A0 u 2 x hu (by decide)
  change MellinOddKKMarkedScalarAtDepth.angular (A+2) (A-1/2+↑(0:ℕ)) (A+↑(0:ℕ)) (J-2*2) J (J-2*0) (2-0) x=form A J 0 x at F0
  change MellinOddKKMarkedScalarAtDepth.angular (A+2) (A-1/2+↑(1:ℕ)) (A+↑(1:ℕ)) (J-2*2) J (J-2*1) (2-1) x=form A J 1 x at F1
  change MellinOddKKMarkedScalarAtDepth.angular (A+2) (A-1/2+↑(2:ℕ)) (A+↑(2:ℕ)) (J-2*2) J (J-2*2) (2-2) x=form A J 2 x at F2
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Nat.mul_zero,Nat.mul_one,Nat.sub_zero,Nat.sub_self,add_zero] at F0 F1 F2 ⊢
  rw [F0,F1,F2]
  rw [show J-(J-2*2)=4 by omega,show J-2*2=J-4 by omega,Nat.cast_sub J0]
  congr 1
  congr 1
  unfold J
  push_cast
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddKKSecondRadialObservation
