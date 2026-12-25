import AdS4CFT3.ThermalHairIsothermalControls
import AdS4CFT3.ThermalHairThermalLandscape

/-!
# Isothermal Jacobian from the physical source and response

The measured order parameter is α=R^(3/2)a; the imposed mixed drive is
j=κ_c α−β.  Neither is the coordinate a by definition. On a branch
through the critical point they take the weighted forms a A and a³ B.
The thermal contour transports the shape even when the incoming source
is varied infinitesimally. Its vertical derivative is nonsingular after
the weights are retained.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qThDrive (g γ b : ℝ) (x : QControl) := -qThLead x*qThQ g γ b x

lemma qThDrive_C1 (g γ b : ℝ) : ContDiffAt ℝ 1 (qThDrive g γ b) (0,b) :=
  (qThLead_C1 b).neg.mul (qThQ_C1 g γ b)

lemma qThDrive_slice (g γ b : ℝ) :
    ∀ᶠ c : ℝ in 𝓝 b, qThDrive g γ b (0,c)=qBareFourth g γ+qShapeFactor*c/2 := by
  filter_upwards [qThQ_slice g γ b] with c h
  rw [qThDrive,qThLead_slice,h]; ring

lemma qThDrive_zero (g γ : ℝ) : qThDrive g γ (qFixBase g γ) (0,qFixBase g γ)=0 := by
  rw [(qThDrive_slice g γ _).self_of_nhds,qFixBase]
  field_simp [qShapeFactor_positive.ne']; ring

lemma qTh_readouts {μ : ℝ} (M : 0<μ) (g γ b a c : ℝ) :
    let x : QControl := (a^2,c)
    let y := qFreeState g γ b x; let R:=qThRad x
    qBFAlpha R a=a*qThLead x ∧ qCritical μ*qBFAlpha R a-qBFBeta R μ a y.1=a^3*qThDrive g γ b x := by
  let x : QControl := (a^2,c); let y := qFreeState g γ b x; let R := qThRad x
  have P : 0<R := Real.exp_pos _
  have V : qHairP a y.1 0=a^3*qFreeP g γ b x := by
    have E : qEvaluate (qPSolve y.1) 0=qFreeP g γ b x := qEvaluate_apply _ qUZero
    exact congrArg (a^3*·) E
  refine ⟨?_,?_⟩
  · unfold qBFAlpha; rw [qThLead_rpow]; ring
  · change qCritical μ*qBFAlpha R a-qBFBeta R μ a y.1=_
    unfold qCritical qBFAlpha qBFBeta
    rw [Real.log_div P.ne' M.ne',V,show Real.log R=x.1*qThRadD x from Real.log_exp _,show R^(3/2:ℝ)=qThLead x from qThLead_rpow x]
    change _=a^3*(-qThLead x*(qFreeP g γ b x-qThRadD x))
    change (3*Real.log 2+Real.log μ)*(qThLead x*a)-qThLead x*(a*(3*Real.log 2-(a^2*qThRadD x-Real.log μ))+a^3*qFreeP g γ b x)=_
    ring

lemma qThK_vertical (g γ b : ℝ) : qGradC (qThK g γ b) (0,b)=2 := by
  apply qGrad_vertical_slice ((qThK_C1 g γ b).differentiableAt one_ne_zero)
  simpa only [qThK_slice,mul_one] using (((hasDerivAt_id' b).const_mul 2).add_const (qTemperatureCoeff γ))

lemma qThLead_vertical (b : ℝ) : qGradC qThLead (0,b)=0 := by
  apply qGrad_vertical_slice ((qThLead_C1 b).differentiableAt one_ne_zero)
  simpa only [qThLead_slice] using (hasDerivAt_const b (1:ℝ))

lemma qThDrive_vertical (g γ b : ℝ) : qGradC (qThDrive g γ b) (0,b)=qShapeFactor/2 := by
  apply qGrad_vertical_slice ((qThDrive_C1 g γ b).differentiableAt one_ne_zero)
  have J := ((((hasDerivAt_id' b).const_mul qShapeFactor).div_const 2).const_add (qBareFourth g γ))
  exact (J.congr_of_eventuallyEq (qThDrive_slice g γ b)).congr_deriv (by ring)

lemma qTh_thermal_vector_at_center (g γ : ℝ) :
    let b:=qFixBase g γ
    qThermalLevelVector (qThK g γ b) (0,b)=((0,qThermalSteep g γ/2):QControl) := by
  dsimp only; unfold qThermalLevelVector
  rw [qThK_slice,qThK_vertical,zero_mul,add_zero]
  congr 1; linarith [qThermal_steep_identity g γ]

def qThLinearJet (K F : QControl→ℝ) (x : QControl) :=
  F x+2*fderiv ℝ F x (qThermalLevelVector K x)
def qThCubicJet (K F : QControl→ℝ) (x : QControl) :=
  3*F x+2*fderiv ℝ F x (qThermalLevelVector K x)

lemma qTh_weighted_jet {K F : QControl→ℝ} {a c : ℝ} {x : ℝ→QControl}
    (A : a≠0) (X : x a=(a^2,c)) (D : ContDiffAt ℝ 1 F (a^2,c))
    (J : HasStrictDerivAt x ((2/a) • qThermalLevelVector K (a^2,c)) a) :
    HasStrictDerivAt (fun t => t*F (x t)) (qThLinearJet K F (a^2,c)) a ∧
    HasStrictDerivAt (fun t => t^3*F (x t)) (a^2*qThCubicJet K F (a^2,c)) a := by
  have G := D.hasStrictFDerivAt_fderiv one_ne_zero
  rw [←X] at G
  have P := G.comp_hasStrictDerivAt a J
  constructor
  · apply ((hasStrictDerivAt_id (𝕜:=ℝ) a).fun_mul P).congr_deriv
    simp only [Function.comp_apply,id_eq,one_mul,X,map_smul,smul_eq_mul,qThLinearJet]
    field_simp [A] <;> ring
  · apply (((hasStrictDerivAt_id (𝕜:=ℝ) a).fun_pow 3).fun_mul P).congr_deriv
    simp only [Function.comp_apply,id_eq,X,map_smul,smul_eq_mul,qThCubicJet]; field_simp [A] <;> ring

lemma qTh_jet_cont {K F : QControl→ℝ} {x : QControl}
    (S : ContDiffAt ℝ 1 K x) (T : ContDiffAt ℝ 1 F x) (N : qGradC K x≠0) :
    ContinuousAt (qThLinearJet K F) x ∧ ContinuousAt (qThCubicJet K F) x := by
  have J := (continuousAt_const (y:=(2:ℝ))).mul ((T.continuousAt_fderiv one_ne_zero).clm_apply (qThermalLevelVector_cont S N))
  exact ⟨T.continuousAt.add J,(continuousAt_const.mul T.continuousAt).add J⟩

/-- The true fixed-temperature inverse susceptibility uses B_canonical.
Unlike the fixed-area result, the shape response does not cancel here:
the Hawking-temperature condition selects a different control velocity. -/
theorem qTh_ordered_response_coefficients (g γ : ℝ) :
    let b:=qFixBase g γ; let z : QControl := (0,b); let K:=qThK g γ b
    qThLinearJet K qThLead z=1 ∧ qThCubicJet K (qThDrive g γ b) z=2*qCanonicalQuartic g γ := by
  dsimp only; unfold qThLinearJet qThCubicJet
  rw [qTh_thermal_vector_at_center,qThLead_slice,qThDrive_zero,qGrad_apply,qGrad_apply,qThLead_vertical,qThDrive_vertical]
  constructor
  · ring
  · unfold qThermalSteep; field_simp [qShapeFactor_positive.ne']; ring

#print axioms qTh_readouts
#print axioms qTh_ordered_response_coefficients
end
end AdS4CFT3.Scalar.Thermal
