import AdS4CFT3.ThermalHairHomogeneousQuotientNormalizedProfileBounds

/-! # Literal normalized horizon lapse and BF quartic potential

The true compact quotient solution supplies continuous-linear
H and A correction profiles of its C¹ Banach coefficient y(s,c).
The actual normalized horizon scalar is H₀(1+sH_h y),
and the original qLSection is a fixed bounded linear integral
of A² times 2γ. Hence the horizon lapse divided by amplitude²
and γ times the horizon potential divided by amplitude² are
genuine C¹ functions of the squared-amplitude control s and c,
with constant bald slices independently of y(0,c). These are
the two physical inputs to the removable Hawking quotient.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set
open scoped Topology

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def quotientSquaredControlHorizonScalar
    (H₀:ℝ) (LH:E→L[ℝ]ℝ) (y:(ℝ×ℝ)→E) (z:ℝ×ℝ):ℝ:=
  H₀*(1+z.1*LH (y z))

def quotientSquaredControlDerivativeProfile
    (LA LE:E→L[ℝ]QuotientWeightProfile) (y:(ℝ×ℝ)→E) (z:ℝ×ℝ):QuotientWeightProfile:=
  (1:QuotientWeightProfile)+z.1 • LA (y z)+z.1 • LE (y z)

def quotientSquaredControlNormalizedHorizonLapse
    (γ:ℝ) (LA LE:E→L[ℝ]QuotientWeightProfile) (LI:QuotientWeightProfile→L[ℝ]ℝ)
    (y:(ℝ×ℝ)→E) (z:ℝ×ℝ):ℝ:=
  2*γ*LI ((quotientSquaredControlDerivativeProfile LA LE y z)^2)

def quotientSquaredControlNormalizedHorizonPotential
    (γ h H₀:ℝ) (LH:E→L[ℝ]ℝ) (y:(ℝ×ℝ)→E) (z:ℝ×ℝ):ℝ:=
  let H:=quotientSquaredControlHorizonScalar H₀ LH y z
  γ*(-(9/8)*H^2+h/4*z.1*H^4)

theorem quotient_squared_control_actual_horizon_potential
    (γ h H₀:ℝ) (LH:E→L[ℝ]ℝ) (y:(ℝ×ℝ)→E) (a c:ℝ):
    let H:=quotientSquaredControlHorizonScalar H₀ LH y (a^2,c)
    γ*(-(9/8)*(a*H)^2+h/4*(a*H)^4)=
      a^2*quotientSquaredControlNormalizedHorizonPotential γ h H₀ LH y (a^2,c):=by
  simp only [quotientSquaredControlNormalizedHorizonPotential]
  ring

theorem quotient_squared_control_horizon_lapse_bald
    (γ:ℝ) (LA LE:E→L[ℝ]QuotientWeightProfile) (LI:QuotientWeightProfile→L[ℝ]ℝ)
    (y:(ℝ×ℝ)→E) (c:ℝ):
    quotientSquaredControlNormalizedHorizonLapse γ LA LE LI y (0,c)=2*γ*LI 1:=by
  simp [quotientSquaredControlNormalizedHorizonLapse,quotientSquaredControlDerivativeProfile]

theorem quotient_squared_control_horizon_potential_bald
    (γ h H₀:ℝ) (LH:E→L[ℝ]ℝ) (y:(ℝ×ℝ)→E) (c:ℝ):
    quotientSquaredControlNormalizedHorizonPotential γ h H₀ LH y (0,c)= -(9/8)*γ*H₀^2:=by
  simp [quotientSquaredControlNormalizedHorizonPotential,quotientSquaredControlHorizonScalar]
  ring

theorem quotient_squared_control_horizon_lapse_C1
    {γ:ℝ} (LA LE:E→L[ℝ]QuotientWeightProfile) (LI:QuotientWeightProfile→L[ℝ]ℝ)
    {y:(ℝ×ℝ)→E} {c₀:ℝ} (Y:ContDiffAt ℝ 1 y (0,c₀)):
    ContDiffAt ℝ 1 (quotientSquaredControlNormalizedHorizonLapse γ LA LE LI y) (0,c₀):=by
  have A:ContDiffAt ℝ 1 (quotientSquaredControlDerivativeProfile LA LE y) (0,c₀):=by
    unfold quotientSquaredControlDerivativeProfile
    exact (contDiffAt_const.add (contDiffAt_fst.smul (LA.contDiff.contDiffAt.comp _ Y))).add
      (contDiffAt_fst.smul (LE.contDiff.contDiffAt.comp _ Y))
  unfold quotientSquaredControlNormalizedHorizonLapse
  exact contDiffAt_const.mul (LI.contDiff.contDiffAt.comp _ (A.pow 2))

theorem quotient_squared_control_horizon_potential_C1
    {γ h H₀:ℝ} (LH:E→L[ℝ]ℝ) {y:(ℝ×ℝ)→E} {c₀:ℝ} (Y:ContDiffAt ℝ 1 y (0,c₀)):
    ContDiffAt ℝ 1 (quotientSquaredControlNormalizedHorizonPotential γ h H₀ LH y) (0,c₀):=by
  have H:ContDiffAt ℝ 1 (quotientSquaredControlHorizonScalar H₀ LH y) (0,c₀):=by
    unfold quotientSquaredControlHorizonScalar
    exact contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_fst.mul (LH.contDiff.contDiffAt.comp _ Y)))
  unfold quotientSquaredControlNormalizedHorizonPotential
  exact contDiffAt_const.mul ((contDiffAt_const.mul (H.pow 2)).add
    ((contDiffAt_const.mul contDiffAt_fst).mul (H.pow 4)))

#print axioms quotient_squared_control_horizon_lapse_C1
#print axioms quotient_squared_control_horizon_potential_C1
end AdS4CFT3.Scalar.Thermal.Homogeneous
