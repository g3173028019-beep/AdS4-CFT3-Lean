import AdS4CFT3.MellinOddKKLowestWaveShellClosed
import AdS4CFT3.MellinOddKKLowestWaveRadialFactor
import AdS4CFT3.MellinOddKKLowestWaveBalancedRadialSum
import AdS4CFT3.MellinOddKKClippedRadialNormalizer
/-!
# Exact factorization of the physically normalized lowest shell

The common original Ward envelope, radial reflection, four-leg
normalization and the genuine displacement-zero projection are
all retained. Every shell factors into one shared physical
lowest-wave prefactor and the corresponding term of the proved
balanced finite radial sum. No fitted angular coefficient
enters this identity.
-/
namespace AdS4CFT3.MellinOddKKLowestWaveShellBalance
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKLowestWaveShellClosed (closed)
open MellinOddKKLowestWaveBalancedRadialSum (term parameter)
noncomputable section

def common (A:ℚ) (J d:ℕ):ℚ:=
  (-1:ℚ)^d*(J.descFactorial (2*d):ℚ)/
    ((d.factorial:ℚ)*poch A d*poch (A+J-d) d*poch (J+1/2-d) d)

set_option maxHeartbeats 4000000 in
theorem exact {A:ℚ} (hA:1/2<A) (J d r:ℕ) (H:2*d≤J) (R:r≤d):
    clipped A J d*radialFactor A J d r*scaleFactor A J r*
      closed (A+r) (J-2*r) (d-r)=common A J d*term A J d r:=by
  let D:=d-r;let a:ℚ:=A+J-d;let b:ℚ:=J+1/2-d;let P:ℚ:=2*A+J-1/2
  have RD:r+D=d:=by unfold D;omega
  have DR:D+r=d:=by unfold D;omega
  have J0:(2:ℚ)*d≤J:=by exact_mod_cast H
  have R2:2*r≤J:=by omega
  have A0:0<A:=by linarith
  have a0:0<a:=by unfold a;linarith [Nat.cast_nonneg (α:=ℚ) d]
  have b0:0<b:=by unfold b;linarith [Nat.cast_nonneg (α:=ℚ) d]
  have P0:0<P:=by unfold P;linarith [Nat.cast_nonneg (α:=ℚ) J]
  have E:((D:ℕ):ℚ)=d-r:=by unfold D;rw [Nat.cast_sub R]
  have S:(((J-2*d:ℕ):ℚ))=J-2*d:=by rw [Nat.cast_sub H];push_cast;ring
  have M:((J-2*r:ℕ):ℚ)=J-2*r:=by rw [Nat.cast_sub R2];push_cast;ring
  have L: J-2*r-2*(d-r)=J-2*d:=by omega
  have F:(J.descFactorial (2*r):ℚ)*((J-2*r).descFactorial (2*D):ℚ)=J.descFactorial (2*d):=by
    have T:=Nat.descFactorial_mul_descFactorial (n:=J) (show 2*r≤2*d by omega)
    rw [show 2*d-2*r=2*D by unfold D;omega] at T
    exact_mod_cast (show J.descFactorial (2*r)*(J-2*r).descFactorial (2*D)=J.descFactorial (2*d) by rw [mul_comm,T])
  have Aappend:poch A d=poch A r*poch (A+r) D:=by rw [←append,RD]
  have Pappend:poch P d=poch P D*poch (P+D) r:=by rw [←append,DR]
  have aappend:poch (a+1/2) d=poch (a+1/2) D*poch (a+1/2+D) r:=by rw [←append,DR]
  have bappend:poch b d=poch b D*poch (b+D) r:=by rw [←append,DR]
  have four:(4:ℚ)^d=4^r*4^D:=by rw [←pow_add,RD]
  have sign:(-1:ℚ)^d=(-1)^r*(-1)^D:=by rw [←pow_add,RD]
  rw [MellinOddKKLowestWaveRadialFactor.exact hA J d r R H]
  unfold clipped
  rw [ite_eq_left H]
  unfold MellinOddKKGeneralRadialEnvelopeFactor.closed scaleFactor closed common term parameter
  dsimp only
  rw [L]
  change (4^d*poch A d^2*poch (A+d+((J-2*d:ℕ):ℚ)+1/2) d/
     ((d.factorial:ℚ)*poch P d*poch (A+d+((J-2*d:ℕ):ℚ)) d))*
    ((-1:ℚ)^r*(d.choose r:ℚ)*poch (P+D) r/poch (1/2+J-r) r)*
    ((J.descFactorial (2*r):ℚ)*poch (A-1/2) r/(4^r*poch A r^3))*
    ((-1:ℚ)^D*((J-2*r).descFactorial (2*D):ℚ)*poch (1/2) D*poch (2*(A+r)+((J-2*r:ℕ):ℚ)-1/2) D/
     (4^D*poch (A+r) D^3*poch (A+r+D+((J-2*d:ℕ):ℚ)+1/2) D))=
    ((-1:ℚ)^d*(J.descFactorial (2*d):ℚ)/((d.factorial:ℚ)*poch A d*poch a d*poch b d))*
      ((d.choose r:ℚ)*poch (1/2) D*poch b D*poch (A-1/2) r*poch (A+J+1/2-r) r)
  rw [S,M,show A+d+((J:ℚ)-2*d)=a by unfold a;ring,
    show A+r+(D:ℚ)+((J:ℚ)-2*d)+1/2=a+1/2 by rw [E];unfold a;ring,
    show 2*(A+r)+((J:ℚ)-2*r)-1/2=P by unfold P;ring,
    show 1/2+J-r=b+D by rw [E];unfold b;ring,
    show A+J+1/2-r=a+1/2+D by rw [E];unfold a;ring]
  rw [Aappend,Pappend,aappend,bappend,four,sign,←F]
  have Z1:poch A r≠0:=(positive A0 _).ne'
  have Z2:poch (A+r) D≠0:=(positive (by positivity) _).ne'
  have Z3:poch P D≠0:=(positive P0 _).ne'
  have Z4:poch (P+D) r≠0:=(positive (by positivity) _).ne'
  have Z5:poch a d≠0:=(positive a0 _).ne'
  have Z6:poch (a+1/2) D≠0:=(positive (by positivity) _).ne'
  have Z7:poch b D≠0:=(positive b0 _).ne'
  have Z8:poch (b+D) r≠0:=(positive (by positivity) _).ne'
  have N1:(4:ℚ)^r≠0:=by positivity
  have N2:(4:ℚ)^D≠0:=by positivity
  have N3:(d.factorial:ℚ)≠0:=by positivity
  have Z6':poch (1/2+a) D≠0:=by rw [add_comm];exact Z6
  field_simp [Z1,Z2,Z3,Z4,Z5,Z6,Z6',Z7,Z8,N1,N2,N3] <;> ring_nf
  all_goals
    calc
      _=(poch (1/2+a) D*(poch (1/2+a) D)⁻¹)*
        (poch (1/2+a+(D:ℚ)) r*(d.choose r:ℚ)*(J.descFactorial (r*2):ℚ)*
          poch (-1/2+A) r*((J-r*2).descFactorial (D*2):ℚ)*poch (1/2) D):=by ac_rfl
      _=_:=by rw [mul_inv_cancel₀ Z6',one_mul]

#print axioms exact
end
end AdS4CFT3.MellinOddKKLowestWaveShellBalance
