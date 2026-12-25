import AdS4CFT3.DiskQESCovariantRadialWeakJacobiFeedbackReciprocity
import AdS4CFT3.DiskQESAngularCompactPhaseTrial

/-! # True radial-background normal Jacobi angular decomposition

The actual Hessian on the radial nonlinear state separates
its height/radial block from its angular-slope block;
the latter retains the mixed spatial/time minor. This
exact zero cross-block identity means that two actual
integer-frequency periodic test pairs have precisely a
cosine-product radial density and a sine-product angular
density, with no fictitious mode decorrelation premise.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def modeRadialNormalJet (k r u : ℝ):ScaledNormalJet:=![k,r,0,u,0]
def modeAngularNormalJet (s v : ℝ):ScaledNormalJet:=![0,0,s,0,v]

theorem radial_jacobi_mode_cross_zero (t h p a k r u s v:ℝ):
    radialScaledHessianPair t h p a (modeRadialNormalJet k r u) (modeAngularNormalJet s v)=0:=by
  unfold radialScaledHessianPair radialScaledSecondPair radialScaledFirst modeRadialNormalJet modeAngularNormalJet
  norm_num

theorem radial_jacobi_mode_split (t h p a k r u s v k' r' u' s' v' c d e f:ℝ):
    radialScaledHessianPair t h p a (c • modeRadialNormalJet k r u+d • modeAngularNormalJet s v)
      (e • modeRadialNormalJet k' r' u'+f • modeAngularNormalJet s' v')=
      c*e*radialScaledHessianPair t h p a (modeRadialNormalJet k r u) (modeRadialNormalJet k' r' u')+
      d*f*radialScaledHessianPair t h p a (modeAngularNormalJet s v) (modeAngularNormalJet s' v'):=by
  let B:=radialScaledJacobiBilinear t h p a
  change B (c • modeRadialNormalJet k r u+d • modeAngularNormalJet s v)
      (e • modeRadialNormalJet k' r' u'+f • modeAngularNormalJet s' v')=_
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  change (e*(c*radialScaledHessianPair t h p a (modeRadialNormalJet k r u) (modeRadialNormalJet k' r' u')+
      d*radialScaledHessianPair t h p a (modeAngularNormalJet s v) (modeRadialNormalJet k' r' u')))+
    f*(c*radialScaledHessianPair t h p a (modeRadialNormalJet k r u) (modeAngularNormalJet s' v')+
      d*radialScaledHessianPair t h p a (modeAngularNormalJet s v) (modeAngularNormalJet s' v'))=_
  rw [radial_jacobi_mode_cross_zero,radial_scaled_hessian_symmetric t h p a (modeAngularNormalJet s v) (modeRadialNormalJet k' r' u'),
    radial_jacobi_mode_cross_zero]
  ring

def actualModeRadialJet (g k:ℝ→ℝ) (t:ℝ):ScaledNormalJet :=
  modeRadialNormalJet (g t) (sqrt (radialWeight t)*deriv g t) (sqrt (radialWeight t)*deriv k t)

def actualModeAngularJet (q:ℕ) (g k:ℝ→ℝ) (t:ℝ):ScaledNormalJet :=
  modeAngularNormalJet (sqrt (angularWeight t)*(-(q:ℝ)*g t)) (sqrt (angularWeight t)*(-(q:ℝ)*k t))

theorem actual_scaled_normal_phase_jet {g k:ℝ→ℝ} (G:ContDiff ℝ 2 g) (K:ContDiff ℝ 2 k)
    (q:ℕ) (β:ℝ) (x:ℝ×ℝ):
    actualScaledNormalJet (compactPhaseTrial q β g) (compactPhaseTrial q β k) x=
      cos ((q:ℝ)*x.2+β) • actualModeRadialJet g k x.1+
      sin ((q:ℝ)*x.2+β) • actualModeAngularJet q g k x.1:=by
  unfold actualScaledNormalJet physicalWeightedR physicalWeightedA measuredGraphR measuredGraphA measuredGraphHeight
  rw [compact_phase_radial G,compact_phase_angular,compact_phase_radial K,compact_phase_angular]
  funext i
  fin_cases i <;>
    norm_num [actualModeRadialJet,actualModeAngularJet,modeRadialNormalJet,modeAngularNormalJet,
      compactPhaseTrial,phaseModeR,phaseModeA,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem actual_radial_jacobi_phase_pair_density {g k g' k':ℝ→ℝ}
    (G:ContDiff ℝ 2 g) (K:ContDiff ℝ 2 k) (G':ContDiff ℝ 2 g') (K':ContDiff ℝ 2 k')
    (q n:ℕ) (β γ:ℝ) (x:ℝ×ℝ) (h p a:ℝ):
    radialScaledHessianPair x.1 h p a
      (actualScaledNormalJet (compactPhaseTrial q β g) (compactPhaseTrial q β k) x)
      (actualScaledNormalJet (compactPhaseTrial n γ g') (compactPhaseTrial n γ k') x)=
        cos ((q:ℝ)*x.2+β)*cos ((n:ℝ)*x.2+γ)*
          radialScaledHessianPair x.1 h p a (actualModeRadialJet g k x.1) (actualModeRadialJet g' k' x.1)+
        sin ((q:ℝ)*x.2+β)*sin ((n:ℝ)*x.2+γ)*
          radialScaledHessianPair x.1 h p a (actualModeAngularJet q g k x.1) (actualModeAngularJet n g' k' x.1):=by
  rw [actual_scaled_normal_phase_jet G K,actual_scaled_normal_phase_jet G' K']
  exact radial_jacobi_mode_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

#print axioms actual_radial_jacobi_phase_pair_density
end AdS4CFT3.DiskQES.Covariant
