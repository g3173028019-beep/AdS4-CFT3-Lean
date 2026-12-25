import AdS4CFT3.MellinOddKKFirstRadialShellPolynomials
import AdS4CFT3.MellinOddKKFirstRadialPublishedFactor
/-!
# Closed two-wave rational readout with all radial normalization

For s=J−2, let a=A+J−1. The absolute normalized r=0
prefactor, r=1 relative factor and the observed angular
polynomial give a single explicitly rational function of
Taylor displacement x. Evaluating at x=0 and x=2 isolates
the two physical even collinear coefficients. The denominator
wave is the normalized leading kernel, not a new input.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialReducedWaves
open MellinOddKKFirstRadialShellPolynomials (polynomial beta₂)
open MellinOddKKFirstRadialPublishedFactor (X Y)
noncomputable section

def norm (A J:ℚ):ℚ:=2*A^2*(2*A+2*J-1)/((2*A+J-1/2)*(A+J-1))

def relative (A J:ℚ):ℚ:=-J*(J-1)*(2*A+J-1/2)*(A-1/2)/(4*A^3*(J-1/2))

def numerator (A J x:ℚ):ℚ:=
  let a:=A+J-1
  let C:=2*a+x
  polynomial A J (a+x) C x/(C*(C+1))

def observed (A J x:ℚ):ℚ:=norm A J*(numerator A J x+relative A J)

def stepTwo (A J:ℚ):ℚ:=
  let a:=A+J-1
  a*(a+1)^2/(4*(2*a+1))

theorem lower {A J:ℚ} (hA:1/2<A) (hJ:2≤J):observed A J 0=Y J:=by
  have A0:0<A:=by linarith
  have J0:0<J:=by linarith
  unfold observed norm numerator relative polynomial beta₂ Y
  dsimp only
  have D1:2*A+J-1/2≠0:=by linarith
  have D2:A+J-1≠0:=by linarith
  have D3:J-1/2≠0:=by linarith
  have D4:2*(A+J-1)+0≠0:=by linarith
  have D5:2*(A+J-1)+0+1≠0:=by linarith
  have D6:2*J-1≠0:=by linarith
  field_simp [D1,D2,D3,D4,D5,D6] <;> ring_nf
  have T:-1+A*2+J*2≠0:=by linarith
  field_simp [T] <;> ring_nf
  have T2:-1+J*2+A*4≠0:=by linarith
  field_simp [T2] <;> ring

theorem upper {A J:ℚ} (hA:1/2<A) (hJ:2≤J):
    stepTwo A J*(observed A J 2-observed A J 0)=X A J:=by
  have A0:0<A:=by linarith
  have E:observed A J 2-observed A J 0=
      norm A J*(numerator A J 2-numerator A J 0):=by unfold observed;ring
  rw [E]
  unfold stepTwo norm numerator polynomial beta₂ X
  dsimp only
  have D1:2*A+J-1/2≠0:=by linarith
  have D2:A+J-1≠0:=by linarith
  have D3:2*(A+J-1)+0≠0:=by linarith
  have D4:2*(A+J-1)+0+1≠0:=by linarith
  have D5:2*(A+J-1)+2≠0:=by linarith
  have D6:2*(A+J-1)+2+1≠0:=by linarith
  have D7:2*A+2*J-1≠0:=by linarith
  have D8:4*A+2*J-1≠0:=by linarith
  have D9:2*(A+J-1)+1≠0:=by linarith
  field_simp [D1,D2,D3,D4,D5,D6,D7,D8,D9] <;> ring_nf
  have T1:-1+A*2+J*2≠0:=by linarith
  have T2:-1+A*4+J*2≠0:=by linarith
  have T3:1-A*6+A*J*12+A^2*8-J*4+J^2*4≠0:=by
    rw [show 1-A*6+A*J*12+A^2*8-J*4+J^2*4=(2*A+2*J-1)*(4*A+2*J-1) by ring]
    exact mul_ne_zero D7 D8
  have T4:A+A*J*4+A^2*2+J+J^2*2≠0:=by
    rw [show A+A*J*4+A^2*2+J+J^2*2=(A+J)*(2*A+2*J+1) by ring]
    positivity
  field_simp [T1,T2,T3,T4] <;> ring

#print axioms lower
#print axioms upper
end
end AdS4CFT3.MellinOddKKFirstRadialReducedWaves
