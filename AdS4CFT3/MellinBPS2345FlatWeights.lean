import AdS4CFT3.MellinBPS2345PhysicalMRV
import AdS4CFT3.MellinBPSFlatMeasuredMasses
/-! Absolute energy-integrated six-harmonic coefficients of the 2345 supergravity residues. -/
namespace AdS4CFT3.MellinBPS2345FlatWeights
open Real
open MellinAllBPSExchangeSupport (Chan E low)
open MellinAllBPSExchangeResidue (scale angular ends radial)
open MellinBPS2345ChannelTensor (k p head basis)
open MellinAllBPSHighEnergyRay (mass)
open MellinBPSFlatMeasuredMasses (factor)
noncomputable section

def coupling (N:ℝ) (x:Chan) (i j:ℕ):ℝ:=
  scale N (k x)*angular (k x) (p x) i j*
  ((-1:ℝ)^(i+j+(p x-low (k x))/2)/((i.factorial:ℝ)*j.factorial*ends (k x) (p x)))

theorem integrated (N:ℝ) (x:Chan) {i j:ℕ} (ij:i+j≤2):
    coupling N x i j*mass (k x) (p x)=head N x 0*basis x i j*factor x:=by
  have P:=MellinBPS2345ChannelTensor.source_basis x ij
  have W:mass (k x) (p x)=radial (k x) (p x) 0*factor x:=by
    cases x <;> exact MellinBPSFlatMeasuredMasses.true_mixed _
  rw [W]
  unfold coupling head;rw [pow_add]
  simp only [div_eq_mul_inv,mul_inv_rev] at P ⊢
  linear_combination (norm:=ring) (scale N (k x)*(-1:ℝ)^((p x-low (k x))/2)*
    (ends (k x) (p x))⁻¹*radial (k x) (p x) 0*factor x)*P

def unit (N:ℝ):ℝ:=sqrt 3/(π*sqrt π*N^(3/2:ℝ))
def relative:Chan→ℝ | .s=> -2/3 | .t=> -2/5 | .u=> -1/2

/-- These ratios are *outputs* of the normalized cubic heads and pole
Gauss summation. They are not solutions of the flat-space Ward zero. -/
theorem absolute {N:ℝ} (hN:0<N) (x:Chan):head N x 0*factor x=relative x*unit N:=by
  rw [MellinBPS2345PhysicalMRV.absolute_heads hN]
  unfold unit
  cases x <;> norm_num [MellinBPS2345PhysicalMRV.expected,factor,relative] <;> ring

theorem every {N:ℝ} (hN:0<N) (x:Chan) {i j:ℕ} (ij:i+j≤2):
    coupling N x i j*mass (k x) (p x)=relative x*unit N*basis x i j:=by
  rw [integrated N x ij,←absolute hN];ring

#print axioms every
end
end AdS4CFT3.MellinBPS2345FlatWeights
