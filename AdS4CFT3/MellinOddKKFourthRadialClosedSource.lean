import AdS4CFT3.MellinOddKKThirdRadialClosedSource
/-!
# Five genuine bare poles of the original fourth inward tree source

The five coefficients come directly from the original exact
charge-residue recurrence at i=4. Each all-spin pole projection
is reduced in the true positive physical domain. The physical
primary still requires the original fourteen ancestor terms.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialClosedSource
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (a₀ B₀ c₀ residue₀)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKSpinFactoredSource (ratio reduced physical)
open MellinOddKKSecondRadialClosedSource (poleTwo poleOne ratio_two ratio_one)
open MellinOddKKThirdRadialClosedSource (poleThree ratio_three)
noncomputable section

def c0 (A:ℚ):ℚ:=3675/(65536*(2*A+1)*(2*A+3)*(2*A+5))
def c1 (A:ℚ):ℚ:=75*(2*A-1)/(16384*(2*A+1)*(2*A+3))
def c2 (A:ℚ):ℚ:=9*(2*A-1)/32768
def c3 (A:ℚ):ℚ:=(2*A-1)*(2*A+1)*(2*A+3)/49152
def c4 (A:ℚ):ℚ:=(2*A-1)^2*(2*A+1)*(2*A+3)*(2*A+5)/196608

theorem res_zero {p:ℚ} (hp:1<p):residue₀ p 4 0=c0 (a₀ p):=by
  unfold residue₀ c0 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring
theorem res_one {p:ℚ} (hp:1<p):residue₀ p 4 1=c1 (a₀ p):=by
  unfold residue₀ c1 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring
theorem res_two {p:ℚ} (hp:1<p):residue₀ p 4 2=c2 (a₀ p):=by
  unfold residue₀ c2 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring
theorem res_three {p:ℚ} (hp:1<p):residue₀ p 4 3=c3 (a₀ p):=by
  unfold residue₀ c3 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring
theorem res_four {p:ℚ} (hp:1<p):residue₀ p 4 4=c4 (a₀ p):=by
  unfold residue₀ c4 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

def poleFour (x J:ℚ):ℚ:=
  (x-4)*(x-3)*(x-2)*(x-1)*(x+1)*(x+2)*(x+3)/
    ((x+J-4)*(x+J-3)*(x+J-2)*(x+J-1)*(x+J+1)*(x+J+2)*(x+J+3)*(x+J+4))

theorem ratio_four {x:ℚ} (hx:4<x) (n:ℕ):ratio x 4 n=poleFour x n:=by
  unfold ratio poleFour
  norm_num [poch]
  have X:0<x:=by linarith
  have N:0≤(n:ℚ):=by positivity
  field_simp (disch:=first | positivity | linarith) <;> ring

def reducedFour (A J:ℚ):ℚ:=
    c0 A*poleFour (A+7/2) J+c1 A*poleThree (A+7/2) J+
    c2 A*poleTwo (A+7/2) J+c3 A*poleOne (A+7/2) J+c4 A/(A+7/2)

theorem actual {p:ℚ} (hp:1<p) (l:ℕ):
    exactSource p 4 l=weight (a₀ p+4) (2*l)*reducedFour (a₀ p) (2*l:ℕ):=by
  rw [physical hp]
  unfold reduced reducedFour
  norm_num only [show (4:ℕ)+1=5 by decide,sum_range_succ,sum_range_zero,zero_add]
  rw [res_zero hp,res_one hp,res_two hp,res_three hp,res_four hp]
  have A:B₀ p+4=a₀ p+7/2:=by unfold a₀ B₀;ring
  have H:4<B₀ p+4:=by unfold B₀;linarith
  norm_num only [Nat.sub_zero,Nat.sub_self,show 4-1=3 by decide,show 4-2=2 by decide,show 4-3=1 by decide]
  rw [ratio_four H,ratio_three (by linarith),ratio_two (by linarith),ratio_one (by linarith),
    MellinOddKKFirstRadialClosedSource.zero_ratio,A]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialClosedSource
