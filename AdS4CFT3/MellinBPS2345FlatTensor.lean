import AdS4CFT3.MellinBPS2345PhysicalMRV
import AdS4CFT3.MellinAllBPSFlatNumerator
/-!
# Crossed polarized flat tensor of the unequal 2345 correlator

The three channel tensors use different exchanged KK charges
p=3,5,4, different signed SO(8) factors and different assignments
of homogeneous pair contractions. They are not copies of one
identical-charge vertex. Their raw sum on s+t+u=0 gives the
eleven-dimensional supersymmetric perfect square.
-/
namespace AdS4CFT3.MellinBPS2345FlatTensor
open MellinAllBPSExchangeSupport (Chan pair four_distinct)
open MellinAllBPSExchangeResidue (kt ku)
open MellinAllBPSFlatNumerator (K₂ homogeneous)
open MellinBPS2345ChannelTensor (k p sigmaLinear tauLinear)
noncomputable section

def angular (x:Chan) (t u X Y Z:ℂ):ℂ:=
  X^2*homogeneous (k x) (p x) 0 0 t u+
  X*Y*(sigmaLinear x:ℂ)*homogeneous (k x) (p x) 1 0 t u+
  X*Z*(tauLinear x:ℂ)*homogeneous (k x) (p x) 0 1 t u

theorem raw_channels (s t u X Y Z:ℂ):
    angular .s t u X Y Z=
      -12*X*(-X*t*u+Y*t^2+Y*t*u+Z*t*u+Z*u^2) ∧
    angular .t u s Z X Y=
      -20*Z*(X*s*u+X*u^2+Y*s^2+Y*s*u-Z*s*u) ∧
    angular .u t s Y X Z=
      -16*Y*(X*s*t+X*t^2-Y*s*t+Z*s^2+Z*s*t):=by
  norm_num [angular,homogeneous,K₂,k,p,pair,four_distinct,kt,ku,Nat.dist,sigmaLinear,tauLinear]
  repeat' constructor
  all_goals ring

def theta (s t u X Y Z:ℂ):ℂ:=(t*u*X+t*s*Y+s*u*Z)^2

/-- Pole-cleared identity; valid algebraically even at a vanishing
energy. Interpreting it as a scattering amplitude requires nonzero stu. -/
theorem square {s t u:ℂ} (plane:s+t+u=0) (X Y Z:ℂ):
    -(2/3*angular .s t u X Y Z*t*u+2/5*angular .t u s Z X Y*s*u+
      1/2*angular .u t s Y X Z*s*t)= -8*theta s t u X Y Z:=by
  obtain ⟨A,B,C⟩:=raw_channels s t u X Y Z
  rw [A,B,C,show u= -s-t by linear_combination plane]
  unfold theta;ring

theorem transverse_zero {s t u:ℂ} (plane:s+t+u=0) {X Y Z:ℂ}
    (ward:t*u*X+t*s*Y+s*u*Z=0):
    2/3*angular .s t u X Y Z*t*u+2/5*angular .t u s Z X Y*s*u+
      1/2*angular .u t s Y X Z*s*t=0:=by
  have S:=square plane X Y Z
  simp only [theta,ward,zero_pow (by decide:2≠0),mul_zero,neg_eq_zero] at S
  exact S

#print axioms raw_channels
#print axioms square
end
end AdS4CFT3.MellinBPS2345FlatTensor
