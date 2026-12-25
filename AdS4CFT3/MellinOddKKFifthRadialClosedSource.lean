import AdS4CFT3.MellinOddKKFourthRadialClosedSource
/-!
# Six genuine bare poles of the original fifth inward tree source

At inward order five the physical residue recurrence has six terms,
each evaluated directly at the original charge p>1. The all-spin
projection is kept absolute. This is the raw source component of
the next physical tree coefficient, before subtracting its true
descendants.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialClosedSource
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (a₀ B₀ c₀ residue₀)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKSpinFactoredSource (ratio reduced physical)
open MellinOddKKSecondRadialClosedSource (poleTwo poleOne ratio_two ratio_one)
open MellinOddKKThirdRadialClosedSource (poleThree ratio_three)
open MellinOddKKFourthRadialClosedSource (poleFour ratio_four)
noncomputable section

def c0 (A:ℚ):ℚ:=59535/(524288*(2*A + 1)*(2*A + 3)*(2*A + 5)*(2*A + 7))
def c1 (A:ℚ):ℚ:=3675*(2*A - 1)/(524288*(2*A + 1)*(2*A + 3)*(2*A + 5))
def c2 (A:ℚ):ℚ:=75*(2*A - 1)/(262144*(2*A + 3))
def c3 (A:ℚ):ℚ:=3*(2*A - 1)*(2*A + 3)/262144
def c4 (A:ℚ):ℚ:=(2*A - 1)*(2*A + 1)*(2*A + 3)*(2*A + 5)/1572864
def c5 (A:ℚ):ℚ:=(2*A - 1)^2*(2*A + 1)*(2*A + 3)*(2*A + 5)*(2*A + 7)/7864320

theorem res0 {p:ℚ} (hp:1<p):residue₀ p 5 0=c0 (a₀ p):=by
  unfold residue₀ c0 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

theorem res1 {p:ℚ} (hp:1<p):residue₀ p 5 1=c1 (a₀ p):=by
  unfold residue₀ c1 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

theorem res2 {p:ℚ} (hp:1<p):residue₀ p 5 2=c2 (a₀ p):=by
  unfold residue₀ c2 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

theorem res3 {p:ℚ} (hp:1<p):residue₀ p 5 3=c3 (a₀ p):=by
  unfold residue₀ c3 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

theorem res4 {p:ℚ} (hp:1<p):residue₀ p 5 4=c4 (a₀ p):=by
  unfold residue₀ c4 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

theorem res5 {p:ℚ} (hp:1<p):residue₀ p 5 5=c5 (a₀ p):=by
  unfold residue₀ c5 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

def poleFive (x J:ℚ):ℚ:=
  (x-5)*(x-4)*(x-3)*(x-2)*(x-1)*(x+1)*(x+2)*(x+3)*(x+4)/
    ((x+J-5)*(x+J-4)*(x+J-3)*(x+J-2)*(x+J-1)*(x+J+1)*(x+J+2)*(x+J+3)*(x+J+4)*(x+J+5))

theorem ratio_five {x:ℚ} (hx:5<x) (n:ℕ):ratio x 5 n=poleFive x n:=by
  unfold ratio poleFive
  norm_num [poch]
  have X:0<x:=by linarith
  have N:0≤(n:ℚ):=by positivity
  field_simp (disch:=first|positivity|linarith) <;> ring

def reducedFive (A J:ℚ):ℚ:=
    c0 A*poleFive (A+9/2) J+c1 A*poleFour (A+9/2) J+c2 A*poleThree (A+9/2) J+
    c3 A*poleTwo (A+9/2) J+c4 A*poleOne (A+9/2) J+c5 A/(A+9/2)

theorem actual {p:ℚ} (hp:1<p) (l:ℕ):
    exactSource p 5 l=weight (a₀ p+5) (2*l)*reducedFive (a₀ p) (2*l:ℕ):=by
  rw [physical hp]
  unfold reduced reducedFive
  norm_num only [show (5:ℕ)+1=6 by decide,sum_range_succ,sum_range_zero,zero_add]
  rw [res0 hp,res1 hp,res2 hp,res3 hp,res4 hp,res5 hp]
  have A:B₀ p+5=a₀ p+9/2:=by unfold a₀ B₀;ring
  have H:5<B₀ p+5:=by unfold B₀;linarith
  norm_num only [Nat.sub_zero,Nat.sub_self,show 5-1=4 by decide,show 5-2=3 by decide,show 5-3=2 by decide,show 5-4=1 by decide]
  rw [ratio_five H,ratio_four (by linarith),ratio_three (by linarith),ratio_two (by linarith),ratio_one (by linarith),
    MellinOddKKFirstRadialClosedSource.zero_ratio,A]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialClosedSource
