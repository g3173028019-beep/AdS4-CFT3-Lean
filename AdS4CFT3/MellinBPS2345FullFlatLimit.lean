import AdS4CFT3.MellinBPS2345FlatWeights
import AdS4CFT3.MellinBPS2345FlatTensor
import AdS4CFT3.MellinAllBPSPhysicalFlatPlane
/-!
# Absolute 2345 flat-space amplitude from the full three-channel pole expansion

The result applies to nonreal fixed-angle rays in each channel,
on the exact constrained Mellin plane. There is no independent
assumption that the missing exchanges sum to their flat symbol:
all signed oscillator strengths were evaluated before this tensor
identity is used.
-/
namespace AdS4CFT3.MellinBPS2345FullFlatLimit
open Filter Finset
open scoped Topology
open MellinAllBPSExchangeSupport (Chan four_distinct pair E)
open MellinBPS2345ChannelTensor (k p basis sigmaLinear tauLinear)
open MellinAllBPSChannelKinematics (degree color)
open MellinAllBPSComplexShell (labels full)
open MellinAllBPSFlatNumerator (homogeneous)
open MellinAllBPSPhysicalFlatPlane (direct leading pref)
open MellinBPS2345FlatTensor (angular theta)
open MellinBPS2345FlatWeights (coupling relative unit)
noncomputable section

theorem basis_set (x:Chan):labels (k x)={(0,0,p x),(0,1,p x),(0,2,p x),
    (1,0,p x),(1,1,p x),(2,0,p x)}:=by cases x <;> decide +kernel

theorem e2 (x:Chan):degree (k x)=2 ∧ E (k x)=2:=by cases x <;> decide

theorem fixed {N:ℝ} (hN:0<N) (x:Chan) {i j:ℕ} (ij:i+j≤2) (X Y Z:ℂ):
    pref N (k x) (i,j,p x) X Y Z*(MellinAllBPSHighEnergyRay.mass (k x) (p x):ℂ)=
      X^(2-i-j)*Y^i*Z^j*((relative x*unit N*basis x i j:ℝ):ℂ):=by
  obtain ⟨D,Ee⟩:=e2 x
  have col:color (k x) (degree (k x)) (p x) i j=
      MellinAllBPSExchangeResidue.angular (k x) (p x) i j:=by
    rw [D,←Ee];rfl
  dsimp only [pref]
  rw [col,D]
  change X^(2-i-j)*Y^i*Z^j*(coupling N x i j:ℂ)*_=_
  rw [mul_assoc,←Complex.ofReal_mul,MellinBPS2345FlatWeights.every hN x ij]

theorem channel {N:ℝ} (hN:0<N) (x:Chan) (s t u X Y Z:ℂ):
    direct N (k x) s t u X Y Z=(relative x*unit N:ℝ)*angular x t u X Y Z/s:=by
  unfold direct
  rw [basis_set]
  have C (i j:ℕ) (ij:i+j≤2):
      pref N (k x) (i,j,p x) X Y Z*homogeneous (k x) (p x) i j t u*
        (MellinAllBPSHighEnergyRay.mass (k x) (p x):ℂ)=X^(2-i-j)*Y^i*Z^j*
          ((relative x*unit N*basis x i j:ℝ):ℂ)*homogeneous (k x) (p x) i j t u:=by
    rw [mul_right_comm,fixed hN x ij]
  norm_num only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
    Finset.sum_singleton,false_and,false_or,not_false_eq_true,and_self,
    and_false,false_iff,not_true_eq_false]
  rw [C 0 0 (by decide),C 0 1 (by decide),C 0 2 (by decide),C 1 0 (by decide),
    C 1 1 (by decide),C 2 0 (by decide)]
  norm_num [basis,angular];push_cast;ring

theorem true_symbol {N:ℝ} (hN:0<N) {s t u:ℂ} (plane:s+t+u=0) (X Y Z:ℂ)
    (S:s≠0) (T:t≠0) (U:u≠0):
    leading N four_distinct s t u X Y Z= -8*(unit N:ℂ)*theta s t u X Y Z/(s*t*u):=by
  change direct N (k .s) s t u X Y Z+direct N (k .t) t u s Z X Y+
    direct N (k .u) u t s Y X Z=_
  rw [channel hN,channel hN,channel hN]
  norm_num only [relative,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_neg,
    Complex.ofReal_ofNat,Complex.ofReal_one]
  calc
    _ = (unit N:ℂ)/(s*t*u)*
        (-(2/3*angular .s t u X Y Z*t*u+2/5*angular .t u s Z X Y*s*u+
          1/2*angular .u t s Y X Z*s*t)) := by field_simp [S,T,U] <;> ring
    _ = _ := by rw [MellinBPS2345FlatTensor.square plane];ring

theorem original {N:ℝ} (hN:0<N) {s t u:ℂ} (plane:s+t+u=0)
    (S:s.im≠0) (T:t.im≠0) (U:u.im≠0) (X Y Z:ℂ):
    Tendsto (fun e:ℝ=>(e:ℂ)*full N four_distinct (s/e) (t/e) X Y Z)
      (𝓝[≠] 0) (𝓝 (-8*(unit N:ℂ)*theta s t u X Y Z/(s*t*u))):=by
  rw [←true_symbol hN plane X Y Z (fun e=>S (by rw [e];rfl))
    (fun e=>T (by rw [e];rfl)) (fun e=>U (by rw [e];rfl))]
  exact MellinAllBPSPhysicalFlatPlane.original N four_distinct plane S T U X Y Z

#print axioms true_symbol
#print axioms original
end
end AdS4CFT3.MellinBPS2345FullFlatLimit
