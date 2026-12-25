import AdS4CFT3.MellinOddKKSecondRadialClosedSource
/-!
# Four exact poles of the original third inward bare Ward source

The genuine residue recursion at q=3 gives four rational
coefficients. Factoring its all-spin angular source separates
the full leading Pochhammer weight and four short simple-pole
ratios. This is the next original source layer, prior to its
nine physical ancestor subtractions.
-/
namespace AdS4CFT3.MellinOddKKThirdRadialClosedSource
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (a₀ B₀ c₀ residue₀)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKSpinFactoredSource (ratio reduced physical)
open MellinOddKKSecondRadialClosedSource (poleTwo poleOne ratio_two ratio_one)
noncomputable section

def c0 (A:ℚ):ℚ:=75/(2048*(2*A+1)*(2*A+3))
def c1 (A:ℚ):ℚ:=9*(2*A-1)/(2048*(2*A+1))
def c2 (A:ℚ):ℚ:=(2*A-1)*(2*A+1)/2048
def c3 (A:ℚ):ℚ:=(2*A-1)^2*(2*A+1)*(2*A+3)/6144

theorem res_zero {p:ℚ} (hp:1<p):residue₀ p 3 0=c0 (a₀ p):=by
  unfold residue₀ c0 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring
theorem res_one {p:ℚ} (hp:1<p):residue₀ p 3 1=c1 (a₀ p):=by
  unfold residue₀ c1 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring
theorem res_two {p:ℚ} (hp:1<p):residue₀ p 3 2=c2 (a₀ p):=by
  unfold residue₀ c2 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring
theorem res_three {p:ℚ} (hp:1<p):residue₀ p 3 3=c3 (a₀ p):=by
  unfold residue₀ c3 a₀ B₀
  norm_num [c₀,poch,B₀]
  field_simp (disch:=positivity) <;> ring

def poleThree (x J:ℚ):ℚ:=
  (x-3)*(x-2)*(x-1)*(x+1)*(x+2)/
    ((x+J-3)*(x+J-2)*(x+J-1)*(x+J+1)*(x+J+2)*(x+J+3))

theorem ratio_three {x:ℚ} (hx:3<x) (n:ℕ):ratio x 3 n=poleThree x n:=by
  unfold ratio poleThree
  norm_num [poch]
  have X:0<x:=by linarith
  have N:0≤(n:ℚ):=by positivity
  field_simp (disch:=first | positivity | linarith) <;> ring

def reducedThree (A J:ℚ):ℚ:=
  c0 A*poleThree (A+5/2) J+c1 A*poleTwo (A+5/2) J+
  c2 A*poleOne (A+5/2) J+c3 A/(A+5/2)

theorem actual {p:ℚ} (hp:1<p) (l:ℕ):
    exactSource p 3 l=weight (a₀ p+3) (2*l)*reducedThree (a₀ p) (2*l:ℕ):=by
  rw [physical hp]
  unfold reduced reducedThree
  norm_num only [show (3:ℕ)+1=4 by decide,sum_range_succ,sum_range_zero,zero_add]
  rw [res_zero hp,res_one hp,res_two hp,res_three hp]
  have A:B₀ p+3=a₀ p+5/2:=by unfold a₀ B₀;ring
  have H:3<B₀ p+3:=by unfold B₀;linarith
  norm_num only [Nat.sub_zero,Nat.sub_self,show 3-1=2 by decide,show 3-2=1 by decide]
  rw [ratio_three H,ratio_two (by linarith),ratio_one (by linarith),MellinOddKKFirstRadialClosedSource.zero_ratio,A]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddKKThirdRadialClosedSource
