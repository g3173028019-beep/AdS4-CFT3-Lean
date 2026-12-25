import AdS4CFT3.MellinOddKKFourthRadialMarkedCoefficients
import AdS4CFT3.MellinOddKKThirdRadialAngularForm
/-!
# Actual fourth-depth original angular shell at all regular spins

For J≥8 the non-clipped fourth-depth original Mack marker has
nine terms. Every lower radial shell uses the already proved
third-, second-, first- and zeroth-depth true shifted markers.
The precise physical beta phase and clipped support are retained.
The actual normalized angular observations feed the genuine
remaining fourth-depth intermediate spin readouts.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialAngularForm
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKMarkedScalarAtDepth (angular scalarMark)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKPrunedShellNormalizedReadout (observed)
noncomputable section

def closedCoeff (A J:ℚ):ℕ→ℕ→ℚ
  | 0,k=>MellinOddKKFourthRadialMarkedData.closedCoeff A J k
  | r+1,k=>MellinOddKKThirdRadialAngularForm.closedCoeff (A+1) (J-2) r k

theorem coefficient {A:ℚ} (hA:0<A) {J r k:ℕ} (HJ:8≤J) (R:r≤4) (K:k≤8-2*r):
    coeff (J-2*r) (4-r) k (A+r)=closedCoeff A J r k:=by
  cases r with
  | zero=>
    simp only [Nat.cast_zero,zero_add,add_zero,mul_zero,Nat.sub_zero,closedCoeff] at K ⊢
    exact MellinOddKKFourthRadialMarkedCoefficients.exact A (by omega) K
  | succ r=>
    have h1:0<A+1:=by positivity
    rw [show J-2*(r+1)=J-2-2*r by omega,show 4-(r+1)=3-r by omega,
      show A+((r+1:ℕ):ℚ)=A+1+r by push_cast;ring,
      MellinOddKKThirdRadialAngularForm.coefficient h1 (by omega:6≤J-2) (by omega:r≤3) (by omega:k≤6-2*r)]
    unfold closedCoeff
    rw [Nat.cast_sub (by omega:2≤J)]
    norm_num

def form (A:ℚ) (J r x:ℕ):ℚ:=
  let a:=A+J-4
  ∑j∈range (9-2*r),∑k∈range (j+1),closedCoeff A J r j*
    (j.choose k:ℚ)*(-1:ℚ)^k*B (A-1/2+r) (A-1/2+r) k 0*
    (x.descFactorial (8-2*r-j):ℚ)*poch (a+x) (j-k)*
    poch (2*a+x+8-2*r-k) k

theorem actual {A:ℚ} (hA:0<A) (u r x:ℕ) (hu:4≤u) (hr:r≤4):
    let J:=2*u;let s:=J-8;let M:=J-2*r
    angular (A+4) (A-1/2+r) (A+r) s M M (4-r) x=form A J r x:=by
  let J:=2*u;let s:=J-8;let M:=J-2*r
  have J0:8≤J:=by unfold J;omega
  have M0:2*(4-r)≤M:=by unfold M;omega
  change angular (A+4) (A-1/2+r) (A+r) s M M (4-r) x=form A J r x
  unfold angular form
  rw [min_eq_right M0,show 2*(4-r)+1=9-2*r by omega]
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
  rw [show M-j-s=8-2*r-j by unfold M s;omega,show M-(M-k)=k by omega]
  have SP:(s:ℚ)=(J:ℚ)-8:=by unfold s;rw [Nat.cast_sub J0];norm_num
  have MP:(M:ℚ)=(J:ℚ)-2*(r:ℚ):=by
    unfold M;rw [Nat.cast_sub (by omega)];push_cast;ring
  rw [SP,MP]
  rw [show A+4+((J:ℚ)-8)+x=A+J-4+x by ring,
    show 2*(A+4)+(J-2*(r:ℚ)-k)+(J-8)+x=2*(A+J-4)+x+8-2*r-k by ring]
  calc
    _=closedCoeff A J r j*(j.choose k:ℚ)*
      ((-1:ℚ)^(j-k)*(-1)^(M-j))*B (A-1/2+r) (A-1/2+r) k 0*
      (x.descFactorial (8-2*r-j):ℚ)*poch (A+J-4+x) (j-k)*
      poch (2*(A+J-4)+x+8-2*r-k) k:=by ac_rfl
    _=_:=by rw [Z]

theorem observation {A:ℚ} (hA:0<A) (u r x:ℕ) (hu:4≤u) (hr:r≤4):
    let J:=2*u
    observed (A+r) (J-2*r) (4-r) x=
      form A J r x/poch (2*(A+J-4)+x) (8-2*r):=by
  let J:=2*u;let s:=J-8;let M:=J-2*r
  have J0:8≤J:=by unfold J;omega
  have D:A+(r:ℚ)+((4-r:ℕ):ℚ)=A+4:=by rw [Nat.cast_sub hr];ring
  have L:M-2*(4-r)=s:=by unfold M s;omega
  change observed (A+r) M (4-r) x=_
  unfold observed
  dsimp only
  rw [D,L,MellinOddKKFactoredLiveMark.angular_exact _ _ _ _ _ _ _ _ (by unfold s M;omega),
    show A+(r:ℚ)-1/2=A-1/2+r by ring,actual hA u r x hu hr]
  have S:(s:ℚ)=J-8:=by unfold s;rw [Nat.cast_sub J0];norm_num
  rw [S,show M-s=8-2*r by unfold M s;omega,show A+4+((J:ℚ)-8)=A+J-4 by ring]

#print axioms observation
end
end AdS4CFT3.MellinOddKKFourthRadialAngularForm
