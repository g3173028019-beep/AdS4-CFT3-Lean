import AdS4CFT3.ThermalHairIsoAreaMaster
import Mathlib.Analysis.Calculus.LHopital

/-!
# Logarithmically weighted redshift at the BF bound

Asymptotic normalization χ→0 alone does not justify dropping the lapse
from the renormalized quadratic surface term, which contains log² r.
The physical BF jets give r³φ′²→0. The true lapse constraint and a
one-dimensional l'Hôpital estimate then give rχ→0, which in turn
controls the logarithmically weighted metric without a sign condition.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

lemma bf_log_pow_over_r {μ : ℝ} (U : 0<μ) (n : ℕ) :
    Tendsto (fun r : ℝ => (qCutScaleLog μ r)^n/r) atTop (𝓝 0) := by
  have Q := Real.tendsto_pow_log_div_mul_add_atTop μ 0 n U.ne'
  have W := Q.comp (tendsto_id.atTop_div_const U)
  apply W.congr'
  filter_upwards with r
  unfold qCutScaleLog
  dsimp only [Function.comp_apply,id_eq]
  field_simp [U.ne'] <;> simp

/-- The scaled derivative required by the radial Einstein lapse
constraint is controlled by the strong BF trace, for arbitrary
response and including a vanishing logarithmic source. -/
lemma QBFScalarTraceAt.lapse_source_decay {μ : ℝ} {φ : ℝ → ℝ} {z : QBFTrace}
    (B : QBFScalarTraceAt μ φ z) (U : 0<μ) :
    Tendsto (fun r : ℝ => r^3*(deriv φ r)^2) atTop (𝓝 0) := by
  have L : Tendsto (fun r => qCutScaleLog μ r/r) atTop (𝓝 0) := by
    simpa only [pow_one] using bf_log_pow_over_r U 1
  have I := tendsto_inv_atTop_zero (𝕜:=ℝ)
  have X : Tendsto (fun r => qBFScaledX φ r/r) atTop (𝓝 0) := by
    have X0 := (B.response.mul I).add (L.const_mul z.source)
    apply (show Tendsto (fun r => (qBFScaledX φ r-z.source*qCutScaleLog μ r)*r⁻¹+
      z.source*(qCutScaleLog μ r/r)) atTop (𝓝 0) by simpa using X0).congr'
    filter_upwards with r
    ring
  have Z : Tendsto (fun r => qBFScaledY φ r/r) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (B.slope_limit U).mul I
  have T := ((Z.sub (X.const_mul (3/2:ℝ))).pow 2)
  apply (show Tendsto (fun r => (qBFScaledY φ r/r-(3/2)*(qBFScaledX φ r/r))^2) atTop (𝓝 0) by
    simpa using T).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r P
  unfold qBFScaledY
  have K : (r^(3/2:ℝ))^2=r^3 := qBFPowerSquare P
  field_simp [P.ne']; linear_combination (norm:=ring_nf) (4*r^2*(deriv φ r)^2)*K

/-- For any actual areal Einstein exterior with BF decay, normalized
lapse is o(1/r). No absolute-integrability premise is postulated. -/
theorem bf_areal_lapse_falloff {g γ R μ : ℝ} {M χ φ : ℝ → ℝ} {z : QBFTrace}
    (A : QArealExterior g γ R M χ φ) (U : 0<μ) (B : QBFScalarTraceAt μ φ z)
    (C : Tendsto χ atTop (𝓝 0)) : Tendsto (fun r => χ r*r) atTop (𝓝 0) := by
  have N : ∀ᶠ r : ℝ in atTop, r≠0 := eventually_ne_atTop 0
  have F : ∀ᶠ r : ℝ in atTop, HasDerivAt χ (qChiPrime γ φ r) r :=
    (eventually_gt_atTop R).mono (fun r p => A.lapse r p)
  have G := N.mono (fun r n => hasDerivAt_inv n)
  have Q : ∀ᶠ r : ℝ in atTop, -(r^2)⁻¹≠0 := N.mono (fun _ n => neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 n)))
  have J : Tendsto (fun r => qChiPrime γ φ r/(-(r^2)⁻¹)) atTop (𝓝 0) := by
    apply (show Tendsto (fun r => γ*(r^3*(deriv φ r)^2)) atTop (𝓝 0) by
      simpa using (B.lapse_source_decay U).const_mul γ).congr'
    filter_upwards [N] with r n
    unfold qChiPrime; field_simp [n]
  simpa only [div_inv_eq_mul] using HasDerivAt.lhopital_zero_atTop F G Q C tendsto_inv_atTop_zero J

lemma bf_redshift_weighted {g γ R μ : ℝ} {M χ φ : ℝ → ℝ} {z : QBFTrace}
    (A : QArealExterior g γ R M χ φ) (U : 0<μ) (B : QBFScalarTraceAt μ φ z)
    (C : Tendsto χ atTop (𝓝 0)) :
    Tendsto (fun r => (Real.exp (-(χ r))-1)*(qCutScaleLog μ r)^2) atTop (𝓝 0) := by
  have W := (bf_areal_lapse_falloff A U B C).mul (bf_log_pow_over_r U 2)
  have E := qExpR_smooth.continuous.continuousAt.tendsto.comp C.neg
  have J := W.neg.mul E
  apply (show Tendsto (fun r => -(χ r*r*((qCutScaleLog μ r)^2/r))*qExpR (-(χ r))) atTop (𝓝 0) by
    simpa only [zero_mul,neg_zero,Function.comp_def] using J).congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with r n
  rw [←qExpR_exact]; field_simp [n]

/-- Both metric factors must be logarithmically normalized; the
exponential lapse factor is recovered from the matter equation. -/
theorem bf_areal_principal_trace {g γ R μ : ℝ} {M χ φ : ℝ → ℝ} {z : QBFTrace}
    (A : QArealExterior g γ R M χ φ) (U : 0<μ) (B : QBFScalarTraceAt μ φ z)
    (C : Tendsto χ atTop (𝓝 0))
    (F : Tendsto (fun r => (qAF M r/r^2-1)*(qCutScaleLog μ r)^2) atTop (𝓝 0)) :
    Tendsto (fun r => (Real.exp (-(χ r))*(qAF M r/r^2)-1)*(qCutScaleLog μ r)^2) atTop (𝓝 0) := by
  have D := Real.continuous_exp.continuousAt.tendsto.comp C.neg
  have J := (D.mul F).add (bf_redshift_weighted A U B C)
  apply (show Tendsto (fun r => Real.exp (-(χ r))*((qAF M r/r^2-1)*(qCutScaleLog μ r)^2)+
    (Real.exp (-(χ r))-1)*(qCutScaleLog μ r)^2) atTop (𝓝 0) by simpa [Function.comp_def] using J).congr'
  filter_upwards with r; ring

lemma qIsoArea_background_trace {μ : ℝ} (U : 0<μ) (g γ a : ℝ) :
    QBFScalarTraceAt μ (qIsoAreaField g γ a) ⟨a,qBFBeta 1 μ a (qIsoAreaY g γ a).1⟩ := by
  have J := qPhysical_BF_data zero_lt_one U a (qIsoAreaY g γ a).1
  change QBFScalarTraceAt μ (qPull 1 (qHairField a (qIsoAreaY g γ a).1)) _
  constructor
  · simpa only [qBFAlpha,Real.one_rpow,one_mul,qBFScaledX,qCutScaleLog,qRadBF,qRadLog,qBFScaledY,qRadBFY] using J.1
  · simpa only [qBFAlpha,Real.one_rpow,one_mul,qBFScaledX,qCutScaleLog,qRadBF,qRadLog,qBFScaledY,qRadBFY] using J.2

/-- No asymptotic lapse or metric-weighted rate is assumed on the
actual hairy fixed-area backgrounds. -/
theorem actual_isoareal_principal_trace {μ : ℝ} (U : 0<μ) (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0, Tendsto (fun r => (qIsoAreaRedshift g γ a r*
      (qIsoAreaBlack g γ a r/r^2)-1)*(qCutScaleLog μ r)^2) atTop (𝓝 0) := by
  filter_upwards [qIsoArea_path g γ] with a p
  obtain ⟨C,F⟩ := qHairPath_uvGeometry p.1 U
  exact bf_areal_principal_trace p.2.self_of_nhds U (qIsoArea_background_trace U g γ a) C F

#print axioms bf_areal_lapse_falloff
#print axioms actual_isoareal_principal_trace
end
end AdS4CFT3.Scalar.Thermal
