import AdS4CFT3.MellinOddRRAllOddBarnesModePolynomial
import AdS4CFT3.MellinOddRROddSevenActualTail
import AdS4CFT3.MellinOddRROddSevenBarnesCrossing
/-!
# All-odd RR outer Barnes column reduced to a finite polynomial Gamma ratio

The real radial KK sum was evaluated exactly for every
Barnes index j. Multiplying the actual first Barnes
coefficient cancels one common Gamma(a+j) factor and
leaves only the shifted ratio Gamma(a+j)/Gamma(11/2+j).
The remaining mode polynomial is the actual source.
-/
namespace AdS4CFT3.MellinOddRRAllOddBarnesOuterCore
open Real Filter Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddNonlocalColumns (value)
open MellinOddRRAllOddBarnesColumnGamma (poly)
noncomputable section

def A (r:ℕ):ℝ:=(r:ℝ)+7/2
def Y (r n:ℕ):ℝ:=2*(r:ℝ)+7+n
def V (r n j:ℕ):ℝ:=Gamma (A r+j)^2*Gamma (A r+n)^2/Gamma (Y r n+j)
def common (r n:ℕ):ℝ:=Gamma (3/2)*Gamma ((r:ℝ)-1/2)*Gamma (A r+n)^2/π
def outer (r n j:ℕ):ℝ:=V r n j*((value r j:ℝ)/π)

theorem exact (r n j:ℕ):
    outer r n j=common r n*(poly r j:ℝ)*
      Gamma ((j:ℝ)+1)*Gamma (A r+j)/(Gamma ((j:ℝ)+11/2)*Gamma (Y r n+j)):=by
  unfold outer V common
  rw [MellinOddRRAllOddBarnesColumnGamma.gamma_column]
  unfold A
  have H:Gamma ((r:ℝ)+7/2+j)≠0:=(Gamma_pos_of_pos (by positivity)).ne'
  field_simp [H] <;> ring

theorem gamma_poch (x:ℚ) (hx:0<x) (j:ℕ):
    (poch x j:ℝ)*Gamma (x:ℝ)=Gamma ((x:ℝ)+j):=
  (MellinOddRROddSevenBarnesCrossing.gamma_shift x hx j).symm

theorem shift_one (j i:ℕ):Gamma ((j:ℝ)+1)*(poch ((j:ℚ)+1) i:ℝ)=Gamma ((j:ℝ)+(i:ℝ)+1):=by
  have H:=gamma_poch ((j:ℚ)+1) (by positivity) i
  push_cast at H
  rw [mul_comm,show (j:ℝ)+i+1=j+1+i by ring]
  exact H

def tailTerm (x y:ℝ) (j:ℕ):ℝ:=Gamma (x+j)/Gamma (y+j)
def tailAnswer (x y:ℝ):ℝ:=Gamma x/Gamma (y-1)/(y-x-1)

theorem tail_sum {x y:ℝ} (hx:0<x) (hy:x+2≤y):
    HasSum (tailTerm x y) (tailAnswer x y):=
  MellinOddRROddSevenActualTail.actual x y hx hy

#print axioms exact
#print axioms tail_sum
end
end AdS4CFT3.MellinOddRRAllOddBarnesOuterCore
