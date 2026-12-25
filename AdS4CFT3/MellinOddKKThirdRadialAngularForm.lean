import AdS4CFT3.MellinOddKKThirdRadialMarkedCoefficients
import AdS4CFT3.MellinOddKKSecondRadialAngularForm
import AdS4CFT3.MellinOddKKPrunedShellNormalizedReadout
/-!
# True normalized sextic/quartic shell angular form at depth three

For even J≥6, the r=0 original sextic coefficients coexist
with the already proved quartic/quadratic/constant coefficients
of shells r=1,2,3 at shifted charge and spin. The original
marked beta phase combines exactly to (-1)^k. Each shell uses
its own spin cap M=J−2r and common lower endpoint s=J−6.
-/
namespace AdS4CFT3.MellinOddKKThirdRadialAngularForm
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKMarkedScalarAtDepth (angular scalarMark)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKThirdRadialMarkedCoefficients (c0 c1 c2 c3 c4 c5 c6)
open MellinOddKKPrunedShellNormalizedReadout (observed)
noncomputable section

def closedCoeff (A J:ℚ):ℕ→ℕ→ℚ
  | 0,0=>c0 A J
  | 0,1=>c1 A J
  | 0,2=>c2 A J
  | 0,3=>c3 A J
  | 0,4=>c4 A J
  | 0,5=>c5 A J
  | 0,6=>c6 A J
  | 0,_=>0
  | r+1,k=>MellinOddKKSecondRadialAngularForm.closedCoeff (A+1) (J-2) r k

theorem coefficient {A:ℚ} (hA:0<A) {J r k:ℕ} (HJ:6≤J) (R:r≤3) (K:k≤6-2*r):
    coeff (J-2*r) (3-r) k (A+r)=closedCoeff A J r k:=by
  cases r with
  | zero=>
    interval_cases k
    · simpa [closedCoeff] using MellinOddKKThirdRadialMarkedCoefficients.zero hA J
    · simpa [closedCoeff] using MellinOddKKThirdRadialMarkedCoefficients.one hA J
    · simpa [closedCoeff] using MellinOddKKThirdRadialMarkedCoefficients.two hA J (by omega)
    · simpa [closedCoeff] using MellinOddKKThirdRadialMarkedCoefficients.three hA J (by omega)
    · simpa [closedCoeff] using MellinOddKKThirdRadialMarkedCoefficients.four hA J (by omega)
    · simpa [closedCoeff] using MellinOddKKThirdRadialMarkedCoefficients.five hA J (by omega)
    · simpa [closedCoeff] using MellinOddKKThirdRadialMarkedCoefficients.six hA J HJ
  | succ r=>
    have h1:0<A+1:=by positivity
    rw [show J-2*(r+1)=J-2-2*r by omega,show 3-(r+1)=2-r by omega,
      show A+((r+1:ℕ):ℚ)=A+1+r by push_cast;ring,
      MellinOddKKSecondRadialAngularForm.coefficient h1 (by omega:4≤J-2) (by omega:r≤2) (by omega:k≤4-2*r)]
    unfold closedCoeff
    rw [Nat.cast_sub (by omega:2≤J)]
    norm_num

def form (A:ℚ) (J r x:ℕ):ℚ:=
  let a:=A+J-3
  ∑j∈range (7-2*r),∑k∈range (j+1),closedCoeff A J r j*
    (j.choose k:ℚ)*(-1:ℚ)^k*B (A-1/2+r) (A-1/2+r) k 0*
    (x.descFactorial (6-2*r-j):ℚ)*poch (a+x) (j-k)*
    poch (2*a+x+6-2*r-k) k

theorem actual {A:ℚ} (hA:0<A) (u r x:ℕ) (hu:3≤u) (hr:r≤3):
    let J:=2*u;let s:=J-6;let M:=J-2*r
    angular (A+3) (A-1/2+r) (A+r) s M M (3-r) x=form A J r x:=by
  let J:=2*u;let s:=J-6;let M:=J-2*r
  have J0:6≤J:=by unfold J;omega
  have M0:2*(3-r)≤M:=by unfold M;omega
  change angular (A+3) (A-1/2+r) (A+r) s M M (3-r) x=form A J r x
  unfold angular form
  rw [min_eq_right M0,show 2*(3-r)+1=7-2*r by omega]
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
    have T:=MellinOddKKBarnesCrossedMoment.signed M k (by omega)
    rw [E,one_mul] at T
    exact T.symm
  rw [show M-j-s=6-2*r-j by unfold M s;omega,show M-(M-k)=k by omega]
  have SP:(s:ℚ)=(J:ℚ)-6:=by unfold s;rw [Nat.cast_sub J0];norm_num
  have MP:(M:ℚ)=(J:ℚ)-2*(r:ℚ):=by
    unfold M;rw [Nat.cast_sub (by omega)];push_cast;ring
  rw [SP,MP]
  rw [show A+3+((J:ℚ)-6)+x=A+J-3+x by ring,
    show 2*(A+3)+(J-2*(r:ℚ)-k)+(J-6)+x=2*(A+J-3)+x+6-2*r-k by ring]
  calc
    _=closedCoeff A J r j*(j.choose k:ℚ)*
      ((-1:ℚ)^(j-k)*(-1)^(M-j))*B (A-1/2+r) (A-1/2+r) k 0*
      (x.descFactorial (6-2*r-j):ℚ)*poch (A+J-3+x) (j-k)*
      poch (2*(A+J-3)+x+6-2*r-k) k:=by ac_rfl
    _=_:=by rw [Z]

theorem observation {A:ℚ} (hA:0<A) (u r x:ℕ) (hu:3≤u) (hr:r≤3):
    let J:=2*u
    observed (A+r) (J-2*r) (3-r) x=
      form A J r x/poch (2*(A+J-3)+x) (6-2*r):=by
  let J:=2*u;let s:=J-6;let M:=J-2*r
  have J0:6≤J:=by unfold J;omega
  have D:A+(r:ℚ)+((3-r:ℕ):ℚ)=A+3:=by rw [Nat.cast_sub hr];ring
  have L:M-2*(3-r)=s:=by unfold M s;omega
  change observed (A+r) M (3-r) x=_
  unfold observed
  dsimp only
  rw [D,L,MellinOddKKFactoredLiveMark.angular_exact _ _ _ _ _ _ _ _ (by unfold s M;omega),
    show A+(r:ℚ)-1/2=A-1/2+r by ring,actual hA u r x hu hr]
  have S:(s:ℚ)=J-6:=by unfold s;rw [Nat.cast_sub J0];norm_num
  rw [S,show M-s=6-2*r by unfold M s;omega,show A+3+((J:ℚ)-6)=A+J-3 by ring]

#print axioms observation
end
end AdS4CFT3.MellinOddKKThirdRadialAngularForm
