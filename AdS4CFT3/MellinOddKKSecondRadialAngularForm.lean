import AdS4CFT3.MellinOddKKSecondRadialMarkedCoefficients
import AdS4CFT3.MellinOddKKMarkedScalarAtDepth
/-!
# Explicit quartic angular formula of each genuine second-depth shell

For even J≥4, r=0,1,2 and surviving j≤4−2r, all original
mark phases combine to (-1)^k. After factoring the same physical
lowest spin s=J−4, every term has three depth-bounded rising
or falling factors and one exact beta moment. The coefficients
are derived from the original quartic or quadratic column
profile, not inferred from any numerical spin ray.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialAngularForm
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKMarkedScalarAtDepth (angular scalarMark)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section

def closedCoeff (A J:ℚ) : ℕ→ℕ→ℚ
  | 0,0=>(A+J)*(A+J+1)/(A*(A+1))
  | 0,1=>2*J*(A+J)*(J-1)/(A^2*(A+1))
  | 0,2=>-J*(J-1)*(2*A^2+2*A*J+2*A-J^2+7*J-6)/(A^2*(A+1)^2)
  | 0,3=>-2*J*(J-3)*(J-2)*(J-1)/(A^2*(A+1)^2)
  | 0,4=>J*(J-3)*(J-2)*(J-1)/(A^2*(A+1)^2)
  | 1,0=>(A+J-1)/(A+1)
  | 1,1=>(J-3)*(J-2)/(A+1)^2
  | 1,2=>-(J-3)*(J-2)/(A+1)^2
  | 2,0=>1
  | _,_=>0

theorem coefficient {A:ℚ} (hA:0<A) {J r j:ℕ} (hJ:4≤J) (hr:r≤2) (hj:j≤4-2*r):
    coeff (J-2*r) (2-r) j (A+r)=closedCoeff A J r j:=by
  interval_cases r
  · interval_cases j
    · simpa [closedCoeff] using MellinOddKKSecondRadialMarkedCoefficients.jzero hA J
    · simpa [closedCoeff] using MellinOddKKSecondRadialMarkedCoefficients.jone hA J
    · simpa [closedCoeff] using MellinOddKKSecondRadialMarkedCoefficients.jtwo hA J (by omega)
    · simpa [closedCoeff] using MellinOddKKSecondRadialMarkedCoefficients.jthree hA J (by omega)
    · simpa [closedCoeff] using MellinOddKKSecondRadialMarkedCoefficients.jfour hA J hJ
  · have A0:0<A+1:=by positivity
    have H2:2≤J-2:=by omega
    interval_cases j
    · rw [show J-2*1=J-2 by omega,show 2-1=1 by decide,Nat.cast_one,
        MellinOddKKFirstRadialMarkedCoefficients.top A0]
      unfold closedCoeff
      rw [Nat.cast_sub (by omega:2≤J)]
      push_cast;ring
    · rw [show J-2*1=J-2 by omega,show 2-1=1 by decide,Nat.cast_one,
        MellinOddKKFirstRadialMarkedCoefficients.middle A0]
      unfold closedCoeff
      rw [Nat.cast_sub (by omega:2≤J)]
      push_cast;ring
    · rw [show J-2*1=J-2 by omega,show 2-1=1 by decide,Nat.cast_one,
        MellinOddKKFirstRadialMarkedCoefficients.bottom A0 _ H2]
      unfold closedCoeff
      rw [Nat.cast_sub (by omega:2≤J)]
      push_cast;ring
  · have E:j=0:=by omega
    subst j
    norm_num [closedCoeff,MellinOddKKFirstRadialMarkedCoefficients.unmarked]

def form (A:ℚ) (J r x:ℕ):ℚ:=
  let a:=A+J-2
  let C:=2*a+x
  let P:=a+x
  ∑j∈range (5-2*r),∑k∈range (j+1),closedCoeff A J r j*
    (j.choose k:ℚ)*(-1:ℚ)^k*B (A-1/2+r) (A-1/2+r) k 0*
    (x.descFactorial (4-2*r-j):ℚ)*poch P (j-k)*
    poch (C+4-2*r-k) (2*r+k)

theorem actual {A:ℚ} (hA:0<A) (u r x:ℕ) (hu:2≤u) (hr:r≤2):
    let J:=2*u;let s:=J-4
    angular (A+2) (A-1/2+r) (A+r) s J (J-2*r) (2-r) x=form A J r x:=by
  let J:=2*u;let s:=J-4;let M:=J-2*r
  have J0:4≤J:=by unfold J;omega
  have M0:2*(2-r)≤M:=by unfold M;omega
  change angular (A+2) (A-1/2+r) (A+r) s J M (2-r) x=form A J r x
  unfold angular form
  rw [min_eq_right M0,show 2*(2-r)+1=5-2*r by omega]
  apply sum_congr rfl;intro j hj
  have :=mem_range.mp hj
  apply sum_congr rfl;intro k hk
  have K:=mem_range.mp hk
  rw [coefficient hA J0 hr (by omega)]
  unfold scalarMark
  have Z:(-1:ℚ)^(j-k)*(-1)^(M-j)=(-1)^k:=by
    rw [←pow_add,show j-k+(M-j)=M-k by omega]
    have E:(-1:ℚ)^M=1:=by
      unfold M J
      rw [show 2*u-2*r=2*(u-r) by omega,pow_mul];norm_num
    have H:=MellinOddKKBarnesCrossedMoment.signed M k (by omega)
    rw [E,one_mul] at H
    exact H.symm
  rw [show M-j-s=4-2*r-j by unfold M s;omega,
      show J-(M-k)=2*r+k by unfold M;omega]
  have SP:(s:ℚ)=(J:ℚ)-4:=by unfold s;rw [Nat.cast_sub J0];norm_num
  have MP:(M:ℚ)=(J:ℚ)-2*(r:ℚ):=by
    unfold M
    rw [Nat.cast_sub (by omega)]
    push_cast;ring
  rw [SP,MP]
  rw [show A+2+((J:ℚ)-4)+x=A+J-2+x by ring,
    show 2*(A+2)+(J-2*(r:ℚ)-k)+(J-4)+x=2*(A+J-2)+x+4-2*r-k by ring]
  calc
    _=closedCoeff A J r j*(j.choose k:ℚ)*
      ((-1:ℚ)^(j-k)*(-1)^(M-j))*B (A-1/2+r) (A-1/2+r) k 0*
      (x.descFactorial (4-2*r-j):ℚ)*poch (A+J-2+x) (j-k)*
      poch (2*(A+J-2)+x+4-2*r-k) (2*r+k):=by ac_rfl
    _=_:=by rw [Z]

#print axioms coefficient
#print axioms actual
end
end AdS4CFT3.MellinOddKKSecondRadialAngularForm
