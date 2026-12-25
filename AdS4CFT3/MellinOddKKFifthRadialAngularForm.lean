import AdS4CFT3.MellinOddKKFifthRadialMarkedCoefficients
import AdS4CFT3.MellinOddKKFourthRadialAngularForm
/-!
# Actual fifth-depth original angular shell at all regular spins

For J≥10 the non-clipped fifth-depth original Mack marker has
eleven terms. Every lower radial shell uses the already proved
fourth-, third-, second-, first- and zeroth-depth true shifted markers.
The precise physical beta phase and clipped support are retained.
The actual normalized angular observations feed the genuine
remaining fifth-depth intermediate spin readouts.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialAngularForm
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKMarkedScalarAtDepth (angular scalarMark)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKPrunedShellNormalizedReadout (observed)
noncomputable section

def closedCoeff (A J:ℚ):ℕ→ℕ→ℚ
  | 0,k=>MellinOddKKFifthRadialMarkedData.closedCoeff A J k
  | r+1,k=>MellinOddKKFourthRadialAngularForm.closedCoeff (A+1) (J-2) r k

theorem coefficient {A:ℚ} (hA:0<A) {J r k:ℕ} (HJ:10≤J) (R:r≤5) (K:k≤10-2*r):
    coeff (J-2*r) (5-r) k (A+r)=closedCoeff A J r k:=by
  cases r with
  | zero=>
    simp only [Nat.cast_zero,zero_add,add_zero,mul_zero,Nat.sub_zero,closedCoeff] at K ⊢
    exact MellinOddKKFifthRadialMarkedCoefficients.exact A (by omega) K
  | succ r=>
    have h1:0<A+1:=by positivity
    rw [show J-2*(r+1)=J-2-2*r by omega,show 5-(r+1)=4-r by omega,
      show A+((r+1:ℕ):ℚ)=A+1+r by push_cast;ring,
      MellinOddKKFourthRadialAngularForm.coefficient h1 (by omega:8≤J-2) (by omega:r≤4) (by omega:k≤8-2*r)]
    unfold closedCoeff
    rw [Nat.cast_sub (by omega:2≤J)]
    norm_num

def form (A:ℚ) (J r x:ℕ):ℚ:=
  let a:=A+J-5
  ∑j∈range (11-2*r),∑k∈range (j+1),closedCoeff A J r j*
    (j.choose k:ℚ)*(-1:ℚ)^k*B (A-1/2+r) (A-1/2+r) k 0*
    (x.descFactorial (10-2*r-j):ℚ)*poch (a+x) (j-k)*
    poch (2*a+x+10-2*r-k) k

theorem actual {A:ℚ} (hA:0<A) (u r x:ℕ) (hu:5≤u) (hr:r≤5):
    let J:=2*u;let s:=J-10;let M:=J-2*r
    angular (A+5) (A-1/2+r) (A+r) s M M (5-r) x=form A J r x:=by
  let J:=2*u;let s:=J-10;let M:=J-2*r
  have J0:10≤J:=by unfold J;omega
  have M0:2*(5-r)≤M:=by unfold M;omega
  change angular (A+5) (A-1/2+r) (A+r) s M M (5-r) x=form A J r x
  unfold angular form
  rw [min_eq_right M0,show 2*(5-r)+1=11-2*r by omega]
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
  rw [show M-j-s=10-2*r-j by unfold M s;omega,show M-(M-k)=k by omega]
  have SP:(s:ℚ)=(J:ℚ)-10:=by unfold s;rw [Nat.cast_sub J0];norm_num
  have MP:(M:ℚ)=(J:ℚ)-2*(r:ℚ):=by
    unfold M;rw [Nat.cast_sub (by omega)];push_cast;ring
  rw [SP,MP]
  rw [show A+5+((J:ℚ)-10)+x=A+J-5+x by ring,
    show 2*(A+5)+(J-2*(r:ℚ)-k)+(J-10)+x=2*(A+J-5)+x+10-2*r-k by ring]
  calc
    _=closedCoeff A J r j*(j.choose k:ℚ)*
      ((-1:ℚ)^(j-k)*(-1)^(M-j))*B (A-1/2+r) (A-1/2+r) k 0*
      (x.descFactorial (10-2*r-j):ℚ)*poch (A+J-5+x) (j-k)*
      poch (2*(A+J-5)+x+10-2*r-k) k:=by ac_rfl
    _=_:=by rw [Z]

theorem observation {A:ℚ} (hA:0<A) (u r x:ℕ) (hu:5≤u) (hr:r≤5):
    let J:=2*u
    observed (A+r) (J-2*r) (5-r) x=
      form A J r x/poch (2*(A+J-5)+x) (10-2*r):=by
  let J:=2*u;let s:=J-10;let M:=J-2*r
  have J0:10≤J:=by unfold J;omega
  have D:A+(r:ℚ)+((5-r:ℕ):ℚ)=A+5:=by rw [Nat.cast_sub hr];ring
  have L:M-2*(5-r)=s:=by unfold M s;omega
  change observed (A+r) M (5-r) x=_
  unfold observed
  dsimp only
  rw [D,L,MellinOddKKFactoredLiveMark.angular_exact _ _ _ _ _ _ _ _ (by unfold s M;omega),
    show A+(r:ℚ)-1/2=A-1/2+r by ring,actual hA u r x hu hr]
  have S:(s:ℚ)=J-10:=by unfold s;rw [Nat.cast_sub J0];norm_num
  rw [S,show M-s=10-2*r by unfold M s;omega,show A+5+((J:ℚ)-10)=A+J-5 by ring]

#print axioms observation
end
end AdS4CFT3.MellinOddKKFifthRadialAngularForm
