import AdS4CFT3.MellinOddKKFifthRadialClosedSource
/-!
# Seven original bare poles of the sixth inward tree residue source

Retain the original residue₀ recurrence at each of the seven
actual pole labels, and the exact collinear inverse at arbitrary
physical charge p>1 and even spin. This is the raw inward-six
physical source, not its primary spectrum until all true lower
Ward descendants have been removed.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialClosedSource
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (a₀ B₀ c₀ residue₀)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKSpinFactoredSource (ratio reduced physical)
open MellinOddKKSecondRadialClosedSource (poleTwo poleOne ratio_two ratio_one)
open MellinOddKKThirdRadialClosedSource (poleThree ratio_three)
open MellinOddKKFourthRadialClosedSource (poleFour ratio_four)
open MellinOddKKFifthRadialClosedSource (poleFive ratio_five)
noncomputable section

def c0 (A:ℚ):ℚ:=2401245/(8388608*(2*A + 1)*(2*A + 3)*(2*A + 5)*(2*A + 7)*(2*A + 9))
def c1 (A:ℚ):ℚ:=59535*(2*A - 1)/(4194304*(2*A + 1)*(2*A + 3)*(2*A + 5)*(2*A + 7))
def c2 (A:ℚ):ℚ:=3675*(2*A - 1)/(8388608*(2*A + 3)*(2*A + 5))
def c3 (A:ℚ):ℚ:=25*(2*A - 1)/2097152
def c4 (A:ℚ):ℚ:=3*(2*A - 1)*(2*A + 3)*(2*A + 5)/8388608
def c5 (A:ℚ):ℚ:=(2*A - 1)*(2*A + 1)*(2*A + 3)*(2*A + 5)*(2*A + 7)/62914560
def c6 (A:ℚ):ℚ:=(2*A - 1)^2*(2*A + 1)*(2*A + 3)*(2*A + 5)*(2*A + 7)*(2*A + 9)/377487360

theorem res0 {p:ℚ} (hp:1<p):residue₀ p 6 0=c0 (a₀ p):=by
  unfold residue₀ c0 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

theorem res1 {p:ℚ} (hp:1<p):residue₀ p 6 1=c1 (a₀ p):=by
  unfold residue₀ c1 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

theorem res2 {p:ℚ} (hp:1<p):residue₀ p 6 2=c2 (a₀ p):=by
  unfold residue₀ c2 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

theorem res3 {p:ℚ} (hp:1<p):residue₀ p 6 3=c3 (a₀ p):=by
  unfold residue₀ c3 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

theorem res4 {p:ℚ} (hp:1<p):residue₀ p 6 4=c4 (a₀ p):=by
  unfold residue₀ c4 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

theorem res5 {p:ℚ} (hp:1<p):residue₀ p 6 5=c5 (a₀ p):=by
  unfold residue₀ c5 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

theorem res6 {p:ℚ} (hp:1<p):residue₀ p 6 6=c6 (a₀ p):=by
  unfold residue₀ c6 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

def poleSix (x J:ℚ):ℚ:=
  (x-6)*(x-5)*(x-4)*(x-3)*(x-2)*(x-1)*(x+1)*(x+2)*(x+3)*(x+4)*(x+5)/
    ((x+J-6)*(x+J-5)*(x+J-4)*(x+J-3)*(x+J-2)*(x+J-1)*
      (x+J+1)*(x+J+2)*(x+J+3)*(x+J+4)*(x+J+5)*(x+J+6))

theorem ratio_six {x:ℚ} (hx:6<x) (n:ℕ):ratio x 6 n=poleSix x n:=by
  unfold ratio poleSix
  norm_num [poch]
  have X:0<x:=by linarith
  have N:0≤(n:ℚ):=by positivity
  field_simp (disch:=first|positivity|linarith) <;> ring

def reducedSix (A J:ℚ):ℚ:=
  c0 A*poleSix (A+11/2) J+c1 A*poleFive (A+11/2) J+c2 A*poleFour (A+11/2) J+
  c3 A*poleThree (A+11/2) J+c4 A*poleTwo (A+11/2) J+c5 A*poleOne (A+11/2) J+c6 A/(A+11/2)

theorem actual {p:ℚ} (hp:1<p) (l:ℕ):
    exactSource p 6 l=weight (a₀ p+6) (2*l)*reducedSix (a₀ p) (2*l:ℕ):=by
  rw [physical hp]
  unfold reduced reducedSix
  norm_num only [show (6:ℕ)+1=7 by decide,sum_range_succ,sum_range_zero,zero_add]
  rw [res0 hp,res1 hp,res2 hp,res3 hp,res4 hp,res5 hp,res6 hp]
  have A:B₀ p+6=a₀ p+11/2:=by unfold a₀ B₀;ring
  have H:6<B₀ p+6:=by unfold B₀;linarith
  norm_num only [Nat.sub_zero,Nat.sub_self,show 6-1=5 by decide,show 6-2=4 by decide,show 6-3=3 by decide,
    show 6-4=2 by decide,show 6-5=1 by decide]
  rw [ratio_six H,ratio_five (by linarith),ratio_four (by linarith),ratio_three (by linarith),
    ratio_two (by linarith),ratio_one (by linarith),MellinOddKKFirstRadialClosedSource.zero_ratio,A]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialClosedSource
