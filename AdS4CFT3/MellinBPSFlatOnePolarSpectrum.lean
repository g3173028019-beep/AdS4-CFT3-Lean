import AdS4CFT3.MellinBPSFlatPhysicalReindex
import AdS4CFT3.MellinBPSUniversalFlatChannelSymbol
/-!
# Full KK sum in a single physical tensor component

There is one residual trace n=E−1−i−j. Its partner has trace n+κs/2.
The normalized two-Casimir sum is related to the original prefactor
*before* eliminating that remaining trace, so relative phases across
different tensor components cannot be freely adjusted.
-/
namespace AdS4CFT3.MellinBPSFlatOnePolarSpectrum
open Finset
open MellinAllBPSExchangeSupport (Weights low transmits)
open MellinAllBPSExchangeResidue (total scale kt ku ks)
open MellinAllBPSChannelKinematics (degree)
open MellinBPSFlatFactorialResidue (common)
open MellinBPSFlatSpinTelescoper (F W)
open MellinAllBPSFlatNumerator (homogeneous)
open MellinBPSFlatPhysicalReindex (width object)
open MellinBPSUniversalFlatChannelSymbol (fact mon)
noncomputable section

def side (k:Weights) (i j:ℕ):ℚ:=F i*F j*F (ku k/2+i)*F (kt k/2+j)
def strength (N:ℝ) (k:Weights) (s:ℂ):ℂ:=
    4*(scale N k*common (total k):ℝ)/(((total k/2-1).factorial:ℂ)*s)

theorem zterm (N:ℝ) (k:Weights) (i j z:ℕ) (s t u X Y Z:ℂ):
    let n:=degree k-i-j-1;let v:=low k+2*(i+j);let m:=n+ks k/2
    object N k i j (i+j+z) s t u X Y Z=
      (X^(degree k-i-j)*Y^i*Z^j*((scale N k*common (total k):ℝ):ℂ)/(s*(side k i j:ℂ)))*
      ((W v n m z:ℂ)*homogeneous k (low k+2*(i+j+z)) i j t u):=by
  dsimp only;unfold object
  rw [if_pos (show i+j ≤ i+j+z by omega)]
  unfold MellinBPSOriginalFlatSpectralWeight.weights side;dsimp only
  rw [show i+j+z-i-j=z by omega]
  push_cast;simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem denominator {k:Weights} (h:width k) (ev:(total k)%2=0) (E2:2≤degree k)
    (i j:ℕ) (H:i+j<degree k):
    low k+2*(i+j)+1+(degree k-i-j-1)+(degree k-i-j-1+ks k/2)=total k/2-1:=by
  have ok:transmits k (low k+2):=by unfold transmits width at *;omega
  have sum_weight:=MellinBPSFlatChargeVertexLevels.degree_sum ok ev
  omega

theorem averaged {k:Weights} (h:width k) (ev:(total k)%2=0) (E2:2≤degree k)
    (N:ℝ) (i j:ℕ) (H:i+j<degree k) {s t u:ℂ} (plane:s+t+u=0) (X Y Z:ℂ):
    let n:=degree k-i-j-1
    ∑z∈range (degree k-i-j),object N k i j (i+j+z) s t u X Y Z=
       strength N k s*(-X*(t*u*((n:ℂ)*(n+(ks k/2:ℕ)))+
         s*t*((i:ℂ)*(i+(ku k/2:ℕ)))+s*u*((j:ℂ)*(j+(kt k/2:ℕ)))))*
         mon (ks k/2) (ku k/2) (kt k/2) X Y Z n i j:=by
  let n:=degree k-i-j-1;let m:=n+ks k/2;let v:=low k+2*(i+j)
  let A:=X^(degree k-i-j)*Y^i*Z^j*((scale N k*common (total k):ℝ):ℂ)/(s*(side k i j:ℂ))
  have hN:degree k-i-j=n+1:=by unfold n;omega
  have V:v+1+n+m=total k/2-1:=denominator h ev E2 i j H
  have kinetic:=MellinBPSFlatSpinKinematics.absolute ev i j n m (by unfold m;omega) plane
  change (∑z∈range (n+1),(W v n m z:ℂ)*homogeneous k (low k+2*(i+j+z)) i j t u)=_ at kinetic
  dsimp only
  calc
    _=A*∑z∈range (n+1),(W v n m z:ℂ)*homogeneous k (low k+2*(i+j+z)) i j t u:=by
       rw [hN,mul_sum];apply sum_congr rfl;intro z hz;exact zterm N k i j z s t u X Y Z
    _=_:=by
      rw [kinetic,V];unfold A strength mon fact side F m;rw [hN,pow_succ]
      push_cast
      rw [Nat.add_comm (ku k/2) i,Nat.add_comm (kt k/2) j]
      simp only [div_eq_mul_inv,mul_inv_rev];ring

#print axioms averaged
end
end AdS4CFT3.MellinBPSFlatOnePolarSpectrum
