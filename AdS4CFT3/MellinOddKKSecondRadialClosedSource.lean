import AdS4CFT3.MellinOddKKFirstRadialClosedSource
/-!
# Three exact poles of the original second inward bare source

The q=2 residue recursion gives three rational coefficients.
With A=a₀(p) the factorization of the projected source uses
x=A+3/2 and t=2,1,0. These identities are derived from the
original radial residue function, prior to descendant subtraction.
They give the actual closed second-depth incoming angular source
for every regular physical charge and arbitrary even spin.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialClosedSource
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (a₀ B₀ c₀ residue₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKSpinFactoredSource (ratio reduced physical)
noncomputable section

def c0 (A:ℚ):ℚ:=9/(256*(2*A+1))
def c1 (A:ℚ):ℚ:=(2*A-1)/128
def c2 (A:ℚ):ℚ:=(2*A-1)^2*(2*A+1)/256

theorem res_zero {p:ℚ} (hp:1<p):residue₀ p 2 0=c0 (a₀ p):=by
  unfold residue₀ c0 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

theorem res_one {p:ℚ} (hp:1<p):residue₀ p 2 1=c1 (a₀ p):=by
  unfold residue₀ c1 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

theorem res_two {p:ℚ} (hp:1<p):residue₀ p 2 2=c2 (a₀ p):=by
  unfold residue₀ c2 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

def poleTwo (x J:ℚ):ℚ:=(x-2)*(x-1)*(x+1)/
  ((x+J-2)*(x+J-1)*(x+J+1)*(x+J+2))

def poleOne (x J:ℚ):ℚ:=(x-1)/((x+J-1)*(x+J+1))

theorem ratio_two {x:ℚ} (hx:2<x) (n:ℕ):ratio x 2 n=poleTwo x n:=by
  unfold ratio poleTwo
  norm_num [poch]
  have x0:0<x:=by linarith
  have D1:x+n-2≠0:=by linarith [Nat.cast_nonneg (α:=ℚ) n]
  have D2:x+n-1≠0:=by linarith [Nat.cast_nonneg (α:=ℚ) n]
  field_simp [x0.ne',D1,D2] <;> ring_nf
  have E:-1+x+(n:ℚ)≠0:=by linarith [Nat.cast_nonneg (α:=ℚ) n]
  field_simp [E] <;> ring

theorem ratio_one {x:ℚ} (hx:2<x) (n:ℕ):ratio x 1 n=poleOne x n:=by
  rw [MellinOddKKFirstRadialClosedSource.inward_ratio]
  unfold poleOne
  have x0:0<x:=by linarith
  have D:x+n-1≠0:=by linarith [Nat.cast_nonneg (α:=ℚ) n]
  field_simp [x0.ne',D] <;> ring

def reducedTwo (A J:ℚ):ℚ:=
  c0 A*poleTwo (A+3/2) J+c1 A*poleOne (A+3/2) J+c2 A/(A+3/2)

theorem actual {p:ℚ} (hp:1<p) (l:ℕ):
    exactSource p 2 l=weight (a₀ p+2) (2*l)*reducedTwo (a₀ p) (2*l:ℕ):=by
  rw [physical hp]
  unfold reduced reducedTwo
  simp only [show 2+1=3 by decide,sum_range_succ,sum_range_zero,zero_add]
  rw [res_zero hp,res_one hp,res_two hp]
  have A:B₀ p+2=a₀ p+3/2:=by unfold a₀ B₀;ring
  have H:2<B₀ p+2:=by unfold B₀;linarith
  norm_num only [Nat.sub_zero,Nat.sub_self,show 2-1=1 by decide]
  rw [ratio_two H,ratio_one H,MellinOddKKFirstRadialClosedSource.zero_ratio,A]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddKKSecondRadialClosedSource
