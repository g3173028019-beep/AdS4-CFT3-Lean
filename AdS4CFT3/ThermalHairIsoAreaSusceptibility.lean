import AdS4CFT3.ThermalHairIsoAreaNodeless

/-!
# Tangent and secant Robin coefficients at fixed horizon area

The Robin parameter imposed on a given hairy background is its
boundary response divided by its source. The neutral perturbation
instead has Robin coefficient equal to the derivative of that
response with respect to source. Their separation at nonzero amplitude
starts at order a² and its sign is controlled by the bare quartic
overlap, not the canonical effective quartic.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qIsoAreaUV (g γ a : ℝ) := qReadHair (qIsoAreaY g γ a)

def qIsoAreaRobin (μ g γ a : ℝ) := qCritical μ+a^2*qIsoAreaUV g γ a

def qIsoAreaResponse (μ g γ a : ℝ) := qBFBeta 1 μ a (qIsoAreaY g γ a).1

def qIsoAreaNeutralRobin (μ g γ a : ℝ) := qBFBeta 1 μ 1 (deriv (qIsoAreaSourceZ g γ) a)

lemma qIsoAreaUV_C1 (g γ : ℝ) : ContDiffAt ℝ 1 (qIsoAreaUV g γ) 0 :=
  qReadHair.contDiff.contDiffAt.comp 0 (qIsoAreaY_C1 g γ)

lemma qIsoAreaUV_zero (g γ : ℝ) : qIsoAreaUV g γ 0= -qBareFourth g γ := by
  have S := (qFreeP_slice g γ 0).self_of_nhds
  simpa [qIsoAreaUV,qIsoAreaY,qFreeP] using S

lemma qIsoAreaBeta_read {μ : ℝ} (U : 0<μ) (a : ℝ) (z : QProfile) :
    qBFBeta 1 μ a z=a*qCritical μ+a^3*qReadZ z := by
  unfold qBFBeta qHairP qCritical
  rw [Real.one_rpow,one_mul,one_div,Real.log_inv]
  have E : qEvaluate (qPSolve z) 0=qReadZ z := qEvaluate_apply _ qUZero
  rw [E]; ring

/-- The following exact identities also include the nonsourced bald
endpoint, without dividing by the vanishing source there. -/
lemma qIsoAreaResponse_eq {μ : ℝ} (U : 0<μ) (g γ a : ℝ) :
    qIsoAreaResponse μ g γ a=a*qIsoAreaRobin μ g γ a := by
  unfold qIsoAreaResponse qIsoAreaRobin qIsoAreaUV
  rw [qIsoAreaBeta_read U]
  change a*qCritical μ+a^3*qReadZ (qIsoAreaY g γ a).1=a*(qCritical μ+a^2*qReadZ (qIsoAreaY g γ a).1)
  ring

lemma qIsoAreaUV_comp_Z (g γ a : ℝ) :
    qReadZ (qIsoAreaSourceZ g γ a)=a^3*qIsoAreaUV g γ a := by
  unfold qIsoAreaSourceZ; rw [map_smul]; rfl

lemma qIsoAreaNeutral_read {μ : ℝ} (U : 0<μ) (g γ a : ℝ) :
    qIsoAreaNeutralRobin μ g γ a=qCritical μ+qReadZ (deriv (qIsoAreaSourceZ g γ) a) := by
  unfold qIsoAreaNeutralRobin; simp only [qIsoAreaBeta_read U,one_pow,one_mul]

/-- Read the derivative of the actual source profile, rather than
differentiating just a formal series at the bifurcation. -/
theorem qIsoArea_neutral_jet {μ : ℝ} (U : 0<μ) (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0, qIsoAreaNeutralRobin μ g γ a=qCritical μ+
      3*a^2*qIsoAreaUV g γ a+a^3*deriv (qIsoAreaUV g γ) a := by
  filter_upwards [(qIsoAreaUV_C1 g γ).eventually (by decide),
    (qIsoAreaSourceZ_C1 g γ).eventually (by decide)] with a C Z
  have D := ((hasDerivAt_id' a).fun_pow 3).fun_mul (C.differentiableAt one_ne_zero).hasDerivAt
  have J := qReadZ.hasFDerivAt.comp_hasDerivAt a (Z.differentiableAt one_ne_zero).hasDerivAt
  have E : (fun x => qReadZ (qIsoAreaSourceZ g γ x))=ᶠ[𝓝 a] (fun x => x^3*qIsoAreaUV g γ x) :=
    Eventually.of_forall (qIsoAreaUV_comp_Z g γ)
  have K := (D.congr_of_eventuallyEq E).unique J
  rw [qIsoAreaNeutral_read U,←K]; dsimp; ring

/-- The actual source-one neutral mode has response equal to the
physical *differential susceptibility*, the derivative with respect
to source along the fixed-area family. -/
theorem actual_isoareal_response_derivative {μ : ℝ} (U : 0<μ) (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0, HasDerivAt (qIsoAreaResponse μ g γ) (qIsoAreaNeutralRobin μ g γ a) a := by
  filter_upwards [(qIsoAreaUV_C1 g γ).eventually (by decide),qIsoArea_neutral_jet U g γ] with a C S
  have J := (hasDerivAt_id' a).fun_mul ((hasDerivAt_const a (qCritical μ)).fun_add
    (((hasDerivAt_id' a).fun_pow 2).fun_mul (C.differentiableAt one_ne_zero).hasDerivAt))
  apply (J.congr_of_eventuallyEq (Eventually.of_forall (qIsoAreaResponse_eq U g γ))).congr_deriv
  rw [S]; dsimp; ring

def qIsoAreaGapCoeff (g γ a : ℝ) := -(2*qIsoAreaUV g γ a+a*deriv (qIsoAreaUV g γ) a)

/-- Exact scaled secant-minus-tangent split, without a denominator at
the bald endpoint. -/
theorem qIsoArea_gap_split {μ : ℝ} (U : 0<μ) (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0, qIsoAreaRobin μ g γ a-qIsoAreaNeutralRobin μ g γ a=
      a^2*qIsoAreaGapCoeff g γ a := by
  filter_upwards [qIsoArea_neutral_jet U g γ] with a E
  rw [E]; unfold qIsoAreaRobin qIsoAreaGapCoeff; ring

lemma qIsoArea_gap_coefficient (g γ : ℝ) :
    Tendsto (qIsoAreaGapCoeff g γ) (𝓝 0) (𝓝 (2*qBareFourth g γ)) := by
  have C := qIsoAreaUV_C1 g γ
  have D : ContinuousAt (deriv (qIsoAreaUV g γ)) 0 :=
    (C.continuousAt_fderiv one_ne_zero).clm_apply (g:=fun _ => 1) continuousAt_const
  have K := ((C.continuousAt.const_mul 2).add (continuousAt_id.mul D)).neg.tendsto
  change Tendsto (qIsoAreaGapCoeff g γ) (𝓝 0) (𝓝 (-(2*qIsoAreaUV g γ 0+0*deriv (qIsoAreaUV g γ) 0))) at K
  simpa only [qIsoAreaUV_zero,zero_mul,add_zero,mul_neg,neg_neg] using K

theorem actual_isoareal_quadratic_robin_gap {μ : ℝ} (U : 0<μ) (g γ : ℝ) :
    Tendsto (fun a => (qIsoAreaRobin μ g γ a-qIsoAreaNeutralRobin μ g γ a)/a^2)
      (𝓝[≠](0:ℝ)) (𝓝 (2*qBareFourth g γ)) := by
  apply ((qIsoArea_gap_coefficient g γ).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (qIsoArea_gap_split U g γ),self_mem_nhdsWithin] with a E N
  rw [E]; field_simp [show a≠0 from N]

/-- The background coupling is strictly on the positive side of its
tangent threshold for all sufficiently small nonzero physical sources
when the scalar quartic is nonnegative and gravity is attractive. -/
theorem actual_isoareal_robin_above_neutral {μ g γ : ℝ} (U : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, qIsoAreaNeutralRobin μ g γ a<qIsoAreaRobin μ g γ a := by
  have J : 0<qBareFourth g γ := add_pos_of_nonneg_of_pos (mul_nonneg G qQuartic_positive.le)
    (mul_pos Y qGravityOverlap_pos)
  have V := (actual_isoareal_quadratic_robin_gap U g γ).eventually (Ioi_mem_nhds (show 0<2*qBareFourth g γ by positivity))
  filter_upwards [V,self_mem_nhdsWithin] with a A N
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sq_pos_of_ne_zero (show a≠0 from N))).mp A)

#print axioms actual_isoareal_response_derivative
#print axioms actual_isoareal_quadratic_robin_gap
#print axioms actual_isoareal_robin_above_neutral
end
end AdS4CFT3.Scalar.Thermal
