import AdS4CFT3.ThermalHairJacobiFamilyJets

/-!
# From a nonlinear static family to the charge-forced Jacobi operator

All equations defining the input are *nonlinear background equations*.
There are no hypotheses that a chosen perturbation solves the linearized
equations. They are obtained by varying the original equations. The
momentum in the input is fixed by equality to D r² F ∂ᵣφ, and is thus not
a freely tunable auxiliary source.

The resulting operator is a static homogeneous one. Global nonlinear
existence is not inferred by differentiating an existing local family.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

/-- A regular local family at parameter b and exterior r>R. Equations
only have to hold eventually in the parameter for each fixed radius.
This accommodates moving horizons without including the horizon in a
joint C² chart. -/
structure QBFArealEquilibria (R γ b : ℝ) (V v1 v2 : ℝ → ℝ)
    (M χ φ P : QBFArealChart → ℝ) : Prop where
  radius : 0<R
  massSmooth : ∀ r, R<r → ContDiffAt ℝ 2 M (b,r)
  lapseSmooth : ∀ r, R<r → ContDiffAt ℝ 2 χ (b,r)
  scalarSmooth : ∀ r, R<r → ContDiffAt ℝ 2 φ (b,r)
  momentumSmooth : ∀ r, R<r → ContDiffAt ℝ 2 P (b,r)
  potential : ∀ r, R<r → HasDerivAt V (v1 (φ (b,r))) (φ (b,r))
  curvature : ∀ r, R<r → HasDerivAt v1 (v2 (φ (b,r))) (φ (b,r))
  mass : ∀ r, R<r → ∀ᶠ s in 𝓝 b,
    qBFRadPartial M s r=γ*r^2*(qBFMetricBlack M s r*(qBFRadPartial φ s r)^2/2+V (φ (s,r)))
  lapse : ∀ r, R<r → ∀ᶠ s in 𝓝 b,
    qBFRadPartial χ s r=-(γ*r)*(qBFRadPartial φ s r)^2
  momentum : ∀ r, R<r → ∀ᶠ s in 𝓝 b,
    P (s,r)=qBFMetricLapse χ s r*r^2*qBFMetricBlack M s r*qBFRadPartial φ s r
  kg : ∀ r, R<r → ∀ᶠ s in 𝓝 b,
    qBFRadPartial P s r=qBFMetricLapse χ s r*r^2*v1 (φ (s,r))

variable {R γ b : ℝ} {V v1 v2 : ℝ → ℝ} {M χ φ P : QBFArealChart → ℝ}

lemma QBFArealEquilibria.physicalMomentum (A : QBFArealEquilibria R γ b V v1 v2 M χ φ P)
    {r : ℝ} (E : R<r) :
    P (b,r)=qBFRadialMomentum (qBFMetricLapse χ b) (qBFMetricBlack M b) (qBFFamilySlice φ b) r := by
  unfold qBFRadialMomentum
  rw [(qBFrad_slice_jet ((A.scalarSmooth r E).differentiableAt (by norm_num))).deriv]
  exact (A.momentum r E).self_of_nhds

/-- No radial equation from the linearization is used in the
construction of the effective background. -/
theorem QBFArealEquilibria.background (A : QBFArealEquilibria R γ b V v1 v2 M χ φ P) :
    QBFJacobiBackground R γ (qBFMetricLapse χ b) (qBFMetricBlack M b)
      (qBFFamilySlice φ b) (fun r => v1 (φ (b,r))) := by
  constructor
  · intro r E
    have Z := qBFrad_slice_jet ((A.lapseSmooth r E).differentiableAt (by norm_num))
    apply Z.neg.exp.congr_deriv
    rw [(A.lapse r E).self_of_nhds,
      (qBFrad_slice_jet ((A.scalarSmooth r E).differentiableAt (by norm_num))).deriv]
    unfold qBFMetricLapse
    simp only [Pi.neg_apply,qBFFamilySlice]
    ring
  · intro r E; exact qBFslice_second_rad E A.scalarSmooth
  · intro r E
    have K := qBFrad_slice_jet ((A.momentumSmooth r E).differentiableAt (by norm_num))
    apply (K.congr_of_eventuallyEq (show
      qBFRadialMomentum (qBFMetricLapse χ b) (qBFMetricBlack M b) (qBFFamilySlice φ b)
        =ᶠ[𝓝 r] qBFFamilySlice P b from by
      filter_upwards [Ioi_mem_nhds E] with t H using (A.physicalMomentum H).symm)).congr_deriv
    exact (A.kg r E).self_of_nhds

/-- The physical momentum perturbation equals the parameter derivative
of the nonlinear family momentum, not the probe expression p w′. -/
theorem QBFArealEquilibria.physicalMomentumTangent (A : QBFArealEquilibria R γ b V v1 v2 M χ φ P)
    {r : ℝ} (E : R<r) :
    qBFParamPartial P b r =
      qBFJacobiMomentum (qBFMetricLapse χ b) (qBFMetricBlack M b) (qBFFamilySlice φ b)
      (qBFParamPartial M b) (qBFParamPartial χ b) (qBFParamPartial φ b) r := by
  have S := qBFNonlinearMomentum_variation (A.radius.trans E).ne'
    ((A.massSmooth r E).differentiableAt (by norm_num)) (A.scalarSmooth r E)
    ((A.lapseSmooth r E).differentiableAt (by norm_num))
  exact (qBFparam_slice_jet ((A.momentumSmooth r E).differentiableAt
    (by norm_num))).unique (S.congr_of_eventuallyEq (A.momentum r E))

/-- Full first variation, including the linearized lapse constraint and
KG equation. The input contains no linearized equations. -/
theorem QBFArealEquilibria.tangent (A : QBFArealEquilibria R γ b V v1 v2 M χ φ P) :
    QBFJacobiTangent R γ (qBFMetricLapse χ b) (qBFMetricBlack M b) (qBFFamilySlice φ b)
      (fun r => v1 (φ (b,r))) (fun r => v2 (φ (b,r))) (qBFParamPartial M b)
      (qBFParamPartial χ b) (qBFParamPartial φ b) := by
  constructor
  · intro r E
    exact (qBFpartial_r_of_s_jet (A.scalarSmooth r E)).differentiableAt
  · intro r E
    have H := qBFNonlinearMass_variation (γ:=γ) (A.radius.trans E).ne'
      ((A.massSmooth r E).differentiableAt (by norm_num)) (A.scalarSmooth r E) (A.potential r E)
    exact qBFpartial_swap (A.massSmooth r E) (H.congr_of_eventuallyEq (A.mass r E))
  · intro r E
    have H := qBFNonlinearLapse_variation (γ:=γ) (A.scalarSmooth r E)
    exact qBFpartial_swap (A.lapseSmooth r E) (H.congr_of_eventuallyEq (A.lapse r E))
  · intro r E
    have H := qBFNonlinearKG_variation ((A.scalarSmooth r E).differentiableAt (by norm_num))
      ((A.lapseSmooth r E).differentiableAt (by norm_num)) (A.curvature r E)
    have S := qBFpartial_swap (A.momentumSmooth r E) (H.congr_of_eventuallyEq (A.kg r E))
    apply S.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds E] with t Q using (A.physicalMomentumTangent Q).symm

/-- The master equation **for the derivative of a nonlinear physical
family**. Its first-law charge and mass reconstruction are returned for
the very same scalar derivative and background metric. -/
theorem on_shell_hair_jacobi_reduction (A : QBFArealEquilibria R γ b V v1 v2 M χ φ P) :
    let D := qBFMetricLapse χ b
    let F := qBFMetricBlack M b
    let f := qBFFamilySlice φ b
    let w := qBFParamPartial φ b
    let m := qBFParamPartial M b
    ∃ J : ℝ, (∀ r, R<r → qBFJacobiCurrent γ D F f m w r=J) ∧
      QBFLoadedMode R D F (qBFJacobiLoad γ J D F f (fun r => v2 (φ (b,r))) w) w ∧
      ∀ r, R<r → m r=qBFMassRebuild γ J D F f w r := by
  obtain ⟨J,H⟩ := qBFJacobiCurrent_constant A.background A.tangent
  refine ⟨J,H,bf_static_einstein_scalar_reduce A.background A.tangent H,?_⟩
  intro r E
  exact qBFMassRebuild_unique (Real.exp_pos _).ne' (H r E)

/-- For the BF polynomial potential, the matter contribution is
D r² (−9/4 + 3 g φ²), not the bare BF mass at finite amplitude. -/
def qBFQuarticForce (g x : ℝ) : ℝ := -(9/4)*x+g*x^3

def qBFQuarticCurvature (g x : ℝ) : ℝ := -(9/4)+3*g*x^2

lemma qBFPotential_to_force (g x : ℝ) :
    HasDerivAt (qBFPotential g) (qBFQuarticForce g x) x := by
  apply ((((hasDerivAt_id' x).fun_pow 2).const_mul (-(9/8:ℝ))).fun_add
    (((hasDerivAt_id' x).fun_pow 4).const_mul (g/4))).congr_deriv
  unfold qBFQuarticForce
  norm_num; ring

lemma qBFForce_to_curvature (g x : ℝ) :
    HasDerivAt (qBFQuarticForce g) (qBFQuarticCurvature g x) x := by
  apply (((hasDerivAt_id' x).const_mul (-(9/4:ℝ))).fun_add
    (((hasDerivAt_id' x).fun_pow 3).const_mul g)).congr_deriv
  unfold qBFQuarticCurvature
  norm_num; ring

#print axioms QBFArealEquilibria.tangent
#print axioms on_shell_hair_jacobi_reduction
end
end AdS4CFT3.Scalar.Thermal
