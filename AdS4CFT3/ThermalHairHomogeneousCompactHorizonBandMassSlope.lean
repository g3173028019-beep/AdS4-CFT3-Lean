import AdS4CFT3.ThermalHairHomogeneousCompactHorizonBandAlgebra
import AdS4CFT3.ThermalHairHomogeneousCompactBlackeningProfileAlgebra
import AdS4CFT3.ThermalHairHomogeneousCompactOriginalSolvedCoefficients

/-! # Construct the actual compact horizon mass-normal profile from the original nonlinear equations

The solved compact Einstein mass equation involves the
radius, regular Jacobians, actual blackening, scalar
gradient and quartic potential. Every coefficient is
bounded on the closed near-horizon band including u=1.
Their genuine Banach first jets construct the mass
normal profile used to compute the physical Hawking
gravity. Thus the mass normal at the moving horizon
is not an independently assumed differentiable datum.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

namespace CompactHorizonBandProfile
variable {t:ℝ}

def coordinate:CompactHorizonBandProfile t (fun _ x=>x):=
  radial id compactUProfile fun _ U=>compactUProfile_apply ⟨(by norm_num:0≤(1/4:ℝ)).trans U.1,U.2⟩

def sqrt:CompactHorizonBandProfile t (fun _ x=>Real.sqrt x):=
  radial Real.sqrt compactSqrtProfile fun _ U=>compactSqrtProfile_apply ⟨(by norm_num:0≤(1/4:ℝ)).trans U.1,U.2⟩

def inverseCoordinate:CompactHorizonBandProfile t (fun _ x=>1/x):=
  radial (fun x=>1/x) compactInverseUProfile (fun _ U=>compactInverseUProfile_apply U)

def inverseSqrt:CompactHorizonBandProfile t (fun _ x=>1/Real.sqrt x):=
  radial (fun x=>1/Real.sqrt x) compactInverseSqrtProfile (fun _ U=>compactInverseSqrtProfile_apply U)

def actualRadius {R:ℝ→ℝ} (D:DifferentiableAt ℝ R t):
    CompactHorizonBandProfile t (compactOriginalRadius R):=
  ((constantParameter R D).mul inverseSqrt).congr
    (Eventually.of_forall fun _ _ _=>by unfold compactOriginalRadius legacyCompactInverseAreal;ring)

def actualInverseRadius {R:ℝ→ℝ} (D:DifferentiableAt ℝ R t) (Rp:0<R t):
    CompactHorizonBandProfile t (fun s u=>1/compactOriginalRadius R s u):=by
  have P:DifferentiableAt ℝ (fun s=>1/R s) t:=
    (hasDerivAt_const t (1:ℝ)).differentiableAt.div D Rp.ne'
  apply (sqrt.mul (constantParameter _ P)).congr
  filter_upwards [D.continuousAt.eventually (Ioi_mem_nhds Rp)] with s Rs u U
  have up:0<u:=(by norm_num:0<(1/4:ℝ)).trans_le U.1
  unfold compactOriginalRadius legacyCompactInverseAreal
  field_simp [Rs.ne',(Real.sqrt_pos.2 up).ne']

def actualJacobian {R:ℝ→ℝ} (D:DifferentiableAt ℝ R t) (Rp:0<R t):
    CompactHorizonBandProfile t (compactOriginalJacobian R):=
  (((const (-2)).mul coordinate).mul (actualInverseRadius D Rp)).congr
    (Eventually.of_forall fun _ _ _=>by unfold compactOriginalJacobian;ring)

def actualInverseJacobian {R:ℝ→ℝ} (D:DifferentiableAt ℝ R t):
    CompactHorizonBandProfile t (compactOriginalInverseJacobian R):=by
  apply (((const (-1/2)).mul (actualRadius D)).mul inverseCoordinate).congr
  filter_upwards with s u U
  have up:0<u:=(by norm_num:0<(1/4:ℝ)).trans_le U.1
  unfold compactOriginalInverseJacobian
  field_simp [up.ne'] <;> ring

def actualBlackening {R:ℝ→ℝ} {m:ℝ→ℝ→ℝ}
    (D:DifferentiableAt ℝ R t) (Rp:0<R t) (M:CompactHorizonBandProfile t m):
    CompactHorizonBandProfile t (compactOriginalBlackening R m):=
  ((((actualRadius D).pow 2).sub (const 1)).sub (((const 2).mul M).mul (actualInverseRadius D Rp))).congr
    (Eventually.of_forall fun _ _ _=>by unfold compactOriginalBlackening;ring)

def quarticPotential (h:ℝ) {φ:ℝ→ℝ→ℝ} (V:CompactHorizonBandProfile t φ):
    CompactHorizonBandProfile t (fun s x=>qBFPotential h (φ s x)):=
  (((const (-(9/8))).mul (V.pow 2)).add ((const (h/4)).mul (V.pow 4))).congr
    (Eventually.of_forall fun _ _ _=>by unfold qBFPotential;ring)

def actualMassSlope {R:ℝ→ℝ} {m φ gφ:ℝ→ℝ→ℝ} (D:DifferentiableAt ℝ R t) (Rp:0<R t)
    (γ h:ℝ) (M:CompactHorizonBandProfile t m) (V:CompactHorizonBandProfile t φ) (G:CompactHorizonBandProfile t gφ):
    CompactHorizonBandProfile t (compactOriginalMassSlope γ h R m φ gφ):=by
  let r:=actualRadius D
  let F:=actualBlackening D Rp M
  let J:=actualJacobian D Rp
  let I:=actualInverseJacobian D
  let kinetic:=((F.mul ((G.mul J).pow 2)).mul (const (1/2)))
  apply ((((const γ).mul (r.pow 2)).mul (kinetic.add (quarticPotential h V))).mul I).congr
  exact Eventually.of_forall fun _ _ _=>by unfold compactOriginalMassSlope;ring

end CompactHorizonBandProfile

#print axioms CompactHorizonBandProfile.actualMassSlope
end AdS4CFT3.Scalar.Thermal.Homogeneous
