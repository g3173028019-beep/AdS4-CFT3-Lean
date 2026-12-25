import AdS4CFT3.MellinBPSFlatChargeVertexLevels
import AdS4CFT3.MellinBPSFlatSpinTelescoper
import AdS4CFT3.MellinAllBPSPhysicalFlatPlane
/-!
# Identifying the physical infinite-pole residue with the signed finite KK weight

This is an equality for each allowed original supermultiplet, not merely
an equality after its spin average. The alternating sign from the angular
harmonic and that of p−L combine to (−1)^z with z=r−i−j. The remaining
independent factorials are exactly the two external transverse trace
multiplicities. No positivity of the signed contribution is required.
-/
namespace AdS4CFT3.MellinBPSOriginalFlatSpectralWeight
open MellinAllBPSExchangeSupport (Weights low transmits)
open MellinAllBPSExchangeResidue (total kt ku ks scale ends)
open MellinAllBPSChannelKinematics (degree color)
open MellinBPSAllColorFactorials (level angularFactor polar arithmetic)
open MellinBPSFlatChargeVertexLevels (product)
open MellinBPSFlatFactorialResidue (vertex common integrated)
open MellinBPSFlatSpinTelescoper (F q W)
open MellinAllBPSPhysicalFlatPlane (pref)
open MellinAllBPSHighEnergyRay (mass)
noncomputable section

def weights (L E g t u r i j:ℕ):ℚ:=
  let s:=L+2*(i+j);let n:=E-i-j-1
  W s n (n+g) (r-i-j)/(F i*F j*F (u+i)*F (t+j))

theorem alternating {i j r:ℕ} (h:i+j≤r):
    (-1:ℚ)^(i+j+r)=(-1:ℚ)^(r-i-j):=by
  rw [show i+j+r=2*(i+j)+(r-i-j) by omega,pow_add,pow_mul];norm_num

theorem fingerprint {k:Weights} {p i j:ℕ} (ok:transmits k p) (ev:(total k)%2=0)
    (h:i+j≤level k p):
    angularFactor k p i j*((-1:ℚ)^(i+j+level k p)/(F i*F j))/
      (product (low k) (degree k) (ks k/2) (level k p):ℚ)=
    weights (low k) (degree k) (ks k/2) (kt k/2) (ku k/2) (level k p) i j:=by
  let L:=low k;let e:=degree k;let g:=ks k/2;let r:=level k p
  let v:=L+2*(i+j);let n:=e-i-j-1;let z:=r-i-j
  have P:p=L+2*r:=(arithmetic ok ev).2.2.2.2.2.1
  have H:r<e:=(arithmetic ok ev).2.2.2.2.2.2.2
  have I:i+j≤r:=h
  have U:((p:ℚ)+1)=v+1+2*(z:ℚ):=by
    have V:p=v+2*z:=by dsimp only [v,z];omega
    exact_mod_cast (show p+1=v+1+2*z by omega)
  have a:v+z=L+r+i+j:=by dsimp only [v,z];omega
  have b:n-z=e-r-1:=by dsimp only [n,z];omega
  have c:n+g-z=e+g-r-1:=by dsimp only [n,z];omega
  have d:v+1+n+z=L+e+r:=by dsimp only [v,n,z];omega
  have f:v+1+(n+g)+z=L+e+g+r:=by dsimp only [v,n,z];omega
  unfold angularFactor;dsimp only;rw [if_pos h,alternating h]
  change (1+(p:ℚ))*F (L+r+i+j)/(F (ku k/2+i)*F z*F (kt k/2+j))*
      ((-1:ℚ)^z/(F i*F j))/(product L e g r:ℚ)=W v n (n+g) z/(F i*F j*F (ku k/2+i)*F (kt k/2+j))
  rw [add_comm (1:ℚ) p,U];unfold W q;rw [a,b,c,d,f]
  unfold product F;push_cast;simp only [div_eq_mul_inv,mul_inv_rev];ring

def raw (N:ℝ) (k:Weights) (p i j:ℕ):ℝ:=
  scale N k*color k (degree k) p i j*
    ((-1:ℝ)^(i+j+level k p)/((i.factorial:ℝ)*j.factorial*ends k p))*mass k p

theorem original {k:Weights} {p i j:ℕ} (ok:transmits k p) (ev:(total k)%2=0)
    (h:i+j≤level k p) (N:ℝ):
    raw N k p i j=scale N k*common (total k)*
      (weights (low k) (degree k) (ks k/2) (kt k/2) (ku k/2) (level k p) i j:ℝ):=by
  obtain H:=fingerprint ok ev h;rw [←H];unfold raw
  rw [polar ok ev]
  have C:=integrated ok ev
  rw [←Nat.cast_mul,MellinBPSFlatChargeVertexLevels.original ok ev] at C
  change mass k p/ends k p=common (total k)/(product (low k) (degree k) (ks k/2) (level k p):ℝ) at C
  unfold F;push_cast
  simp only [div_eq_mul_inv,mul_inv_rev] at C ⊢
  linear_combination (norm:=ring)
    (scale N k*(angularFactor k p i j:ℝ)*(-1)^(i+j+level k p)*
      (i.factorial:ℝ)⁻¹*(j.factorial:ℝ)⁻¹)*C

theorem with_polar {k:Weights} {p i j:ℕ} (ok:transmits k p) (ev:(total k)%2=0)
    (h:i+j≤level k p) (N:ℝ) (X Y Z:ℂ):
    pref N k (i,j,p) X Y Z*(mass k p:ℂ)=
      X^(degree k-i-j)*Y^i*Z^j*(scale N k*common (total k)*
        ((weights (low k) (degree k) (ks k/2) (kt k/2) (ku k/2) (level k p) i j:ℚ):ℝ):ℝ):=by
  rw [←original ok ev h];unfold pref raw level;dsimp only
  push_cast;ring

theorem omitted {k:Weights} {p i j:ℕ} (ok:transmits k p) (ev:(total k)%2=0)
    (h:level k p < i + j) (N:ℝ) (X Y Z:ℂ):pref N k (i,j,p) X Y Z=0:=by
  unfold pref;dsimp only;rw [(MellinBPSAllColorFactorials.strict_cutoff ok ev).mpr h];simp

#print axioms fingerprint
#print axioms with_polar
end
end AdS4CFT3.MellinBPSOriginalFlatSpectralWeight
