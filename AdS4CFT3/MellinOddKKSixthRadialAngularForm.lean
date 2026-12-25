import AdS4CFT3.MellinOddKKSixthRadialMarkedCoefficients
import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Actual sixth-depth original angular shell at all regular spins

For J≥12 the non-clipped sixth-depth original Mack marker has
thirteen terms. Every lower radial shell uses the already proved
fifth-, fourth-, third-, second-, first- and zeroth-depth true shifted markers.
The precise physical beta phase and clipped support are retained.
The actual normalized angular observations feed the genuine
remaining sixth-depth intermediate spin readouts.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialAngularForm
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKMarkedScalarAtDepth (angular scalarMark)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKPrunedShellNormalizedReadout (observed)
noncomputable section

def closedCoeff (A J:ℚ):ℕ→ℕ→ℚ
  | 0,k=>MellinOddKKSixthRadialMarkedData.closedCoeff A J k
  | r+1,k=>MellinOddKKFifthRadialAngularForm.closedCoeff (A+1) (J-2) r k

theorem coefficient {A:ℚ} (hA:0<A) {J r k:ℕ} (HJ:12≤J) (R:r≤6) (K:k≤12-2*r):
    coeff (J-2*r) (6-r) k (A+r)=closedCoeff A J r k:=by
  cases r with
  | zero=>
    simp only [Nat.cast_zero,zero_add,add_zero,mul_zero,Nat.sub_zero,closedCoeff] at K ⊢
    exact MellinOddKKSixthRadialMarkedCoefficients.exact A (by omega) K
  | succ r=>
    have h1:0<A+1:=by positivity
    rw [show J-2*(r+1)=J-2-2*r by omega,show 6-(r+1)=5-r by omega,
      show A+((r+1:ℕ):ℚ)=A+1+r by push_cast;ring,
      MellinOddKKFifthRadialAngularForm.coefficient h1 (by omega:10≤J-2) (by omega:r≤5) (by omega:k≤10-2*r)]
    unfold closedCoeff
    rw [Nat.cast_sub (by omega:2≤J)]
    norm_num

def form (A:ℚ) (J r x:ℕ):ℚ:=
  let a:=A+J-6
  ∑j∈range (13-2*r),∑k∈range (j+1),closedCoeff A J r j*
    (j.choose k:ℚ)*(-1:ℚ)^k*B (A-1/2+r) (A-1/2+r) k 0*
    (x.descFactorial (12-2*r-j):ℚ)*poch (a+x) (j-k)*
    poch (2*a+x+12-2*r-k) k

theorem actual {A:ℚ} (hA:0<A) (u r x:ℕ) (hu:6≤u) (hr:r≤6):
    let J:=2*u;let s:=J-12;let M:=J-2*r
    angular (A+6) (A-1/2+r) (A+r) s M M (6-r) x=form A J r x:=by
  let J:=2*u;let s:=J-12;let M:=J-2*r
  have J0:12≤J:=by unfold J;omega
  have M0:2*(6-r)≤M:=by unfold M;omega
  change angular (A+6) (A-1/2+r) (A+r) s M M (6-r) x=form A J r x
  unfold angular form
  rw [min_eq_right M0,show 2*(6-r)+1=13-2*r by omega]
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
  rw [show M-j-s=12-2*r-j by unfold M s;omega,show M-(M-k)=k by omega]
  have SP:(s:ℚ)=(J:ℚ)-12:=by unfold s;rw [Nat.cast_sub J0];norm_num
  have MP:(M:ℚ)=(J:ℚ)-2*(r:ℚ):=by
    unfold M;rw [Nat.cast_sub (by omega)];push_cast;ring
  rw [SP,MP]
  rw [show A+6+((J:ℚ)-12)+x=A+J-6+x by ring,
    show 2*(A+6)+(J-2*(r:ℚ)-k)+(J-12)+x=2*(A+J-6)+x+12-2*r-k by ring]
  calc
    _=closedCoeff A J r j*(j.choose k:ℚ)*
      ((-1:ℚ)^(j-k)*(-1)^(M-j))*B (A-1/2+r) (A-1/2+r) k 0*
      (x.descFactorial (12-2*r-j):ℚ)*poch (A+J-6+x) (j-k)*
      poch (2*(A+J-6)+x+12-2*r-k) k:=by ac_rfl
    _=_:=by rw [Z]

theorem observation {A:ℚ} (hA:0<A) (u r x:ℕ) (hu:6≤u) (hr:r≤6):
    let J:=2*u
    observed (A+r) (J-2*r) (6-r) x=
      form A J r x/poch (2*(A+J-6)+x) (12-2*r):=by
  let J:=2*u;let s:=J-12;let M:=J-2*r
  have J0:12≤J:=by unfold J;omega
  have D:A+(r:ℚ)+((6-r:ℕ):ℚ)=A+6:=by rw [Nat.cast_sub hr];ring
  have L:M-2*(6-r)=s:=by unfold M s;omega
  change observed (A+r) M (6-r) x=_
  unfold observed
  dsimp only
  rw [D,L,MellinOddKKFactoredLiveMark.angular_exact _ _ _ _ _ _ _ _ (by unfold s M;omega),
    show A+(r:ℚ)-1/2=A-1/2+r by ring,actual hA u r x hu hr]
  have S:(s:ℚ)=J-12:=by unfold s;rw [Nat.cast_sub J0];norm_num
  rw [S,show M-s=12-2*r by unfold M s;omega,show A+6+((J:ℚ)-12)=A+J-6 by ring]

#print axioms observation
end
end AdS4CFT3.MellinOddKKSixthRadialAngularForm
