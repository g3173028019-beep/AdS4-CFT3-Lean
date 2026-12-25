import AdS4CFT3.MellinBPS3333IntegratedCouplings
import AdS4CFT3.MellinBPSPublishedFlatPolar
/-!
# The two different 3333 supermultiplets reconstruct the full 11d tensor

In units of 1/(sqrt(2) π N^(3/2)), stress and massive multiplets
carry −9/8 and 3/40. Neither homogeneous angular polynomial alone
has the published eleven-dimensional factorization. Their crossed
sum has the additional degree-one singlet X+Y+Z beyond the Ward
square. This theorem is pole cleared and has no excluded polarization.
-/
namespace AdS4CFT3.MellinBPS3333FlatFactorization
open Finset
open MellinAllBPSPairedResidue (multiplier)
open MellinBPS3333IntegratedCouplings (scale₁ scale₂)
open MellinBPSPublishedFlatPolar (theta reduced numerator)
open MellinAllBPSExchangeSupport (triple)
noncomputable section

def top (h i j:ℕ) (t u:ℂ):ℂ:=
  4*(i:ℂ)^2*t^2+4*(j:ℂ)^2*u^2+
    (4*(h:ℂ)*(h+1)-4*((i:ℂ)+j)-8*i*j)*t*u

def layer (h:ℕ) (t u X Y Z:ℂ):ℂ:=
  ∑i∈range 4,∑j∈range (4-i),X^(3-i-j)*Y^i*Z^j*(multiplier h i j:ℂ)*top h i j t u

def direct (t u X Y Z:ℂ):ℂ:=
  (scale₁:ℂ)*layer 1 t u X Y Z+(scale₂:ℂ)*layer 2 t u X Y Z

theorem stress (t u X Y Z:ℂ):layer 1 t u X Y Z=
    X^3*top 1 0 0 t u-2*X^2*Y*top 1 1 0 t u-2*X^2*Z*top 1 0 1 t u:=by
  norm_num [layer,Finset.sum_range_succ,multiplier];ring

theorem massive (t u X Y Z:ℂ):layer 2 t u X Y Z=
    X^3*top 2 0 0 t u-6*X^2*Y*top 2 1 0 t u-6*X^2*Z*top 2 0 1 t u+
    6*X*Y^2*top 2 2 0 t u+24*X*Y*Z*top 2 1 1 t u+6*X*Z^2*top 2 0 2 t u:=by
  norm_num [layer,Finset.sum_range_succ,multiplier];ring

theorem symbol {s t u:ℂ} (plane:s+t+u=0) (X Y Z:ℂ):
    direct t u X Y Z*t*u+direct u s Z X Y*s*u+direct t s Y X Z*s*t=
      -36/5*numerator triple s t u X Y Z:=by
  have P:reduced triple 1 X Y Z=X+Y+Z:=(MellinBPSPublishedFlatPolar.four_and_three X Y Z).2
  have D:MellinAllBPSChannelKinematics.degree triple=3:=by decide
  unfold numerator;rw [D];norm_num only [Nat.reduceLT,Nat.reduceSub,if_false];rw [P]
  unfold direct;simp only [stress,massive]
  rw [show u= -s-t by linear_combination plane]
  norm_num [scale₁,scale₂,top,theta];ring

#print axioms symbol
end
end AdS4CFT3.MellinBPS3333FlatFactorization
