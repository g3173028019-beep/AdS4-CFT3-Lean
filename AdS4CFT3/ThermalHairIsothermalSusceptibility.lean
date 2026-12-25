import AdS4CFT3.ThermalHairIsothermalEquilibria

/-!
# Local source inversion at fixed physical temperature

For every sufficiently small ordered background this constructs the
actual nonlinear response curve for every small external drive j. Its
strict derivative dα/dj is determined by the measured physical BF
data, and not by substituting the background amplitude in an off-shell
Landau free energy. Different implicit contour choices give the same
susceptibility by the two-control Jacobian.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qIsoAlpha (C : ℝ→ℝ) (t : ℝ) := qBFAlpha (qIsoR C t) t
def qIsoDrive (μ g γ : ℝ) (C : ℝ→ℝ) (t : ℝ) :=
  qCritical μ*qIsoAlpha C t-qBFBeta (qIsoR C t) μ t (qIsoY g γ (qFixBase g γ) C t).1

def qIsoAlphaSlope (g γ a : ℝ) :=
  qThLinearJet (qThK g γ (qFixBase g γ)) qThLead (qFixedX g γ (a^2))

def qIsoDriveCoeff (g γ a : ℝ) :=
  qThCubicJet (qThK g γ (qFixBase g γ)) (qThDrive g γ (qFixBase g γ)) (qFixedX g γ (a^2))

def qIsothermalSusceptibility (g γ a : ℝ) := qIsoAlphaSlope g γ a/(a^2*qIsoDriveCoeff g γ a)

lemma qIso_slope_limits (g γ : ℝ) :
    Tendsto (qIsoAlphaSlope g γ) (𝓝 0) (𝓝 1) ∧
    Tendsto (qIsoDriveCoeff g γ) (𝓝 0) (𝓝 (2*qCanonicalQuartic g γ)) := by
  let b:=qFixBase g γ
  have G:=qThK_C1 g γ b
  have N : qGradC (qThK g γ b) (0,b)≠0 := by rw [qThK_vertical]; norm_num
  have A:=(qTh_jet_cont G (qThLead_C1 b) N).1.tendsto.comp (qFixedControls_tendsto g γ)
  have B:=(qTh_jet_cont G (qThDrive_C1 g γ b) N).2.tendsto.comp (qFixedControls_tendsto g γ)
  have J:=qTh_ordered_response_coefficients g γ
  exact ⟨J.1 ▸ A,J.2 ▸ B⟩

lemma qIso_slope_positive {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝 0, 0<qIsoAlphaSlope g γ a ∧ 0<qIsoDriveCoeff g γ a :=
  ((qIso_slope_limits g γ).1.eventually (Ioi_mem_nhds zero_lt_one)).and
    ((qIso_slope_limits g γ).2.eventually (Ioi_mem_nhds (mul_pos (by norm_num) (qCanonicalQuartic_pos G Y))))

lemma QNonlinearIsotherm.centerControl {g γ a : ℝ} {C : ℝ→ℝ} (H : QNonlinearIsotherm g γ a C) :
    qIsoX C a=qFixedX g γ (a^2) := by change (a^2,C a)=(a^2,qTC g γ a); rw [H.center]

lemma QNonlinearIsotherm.zeroDrive {μ g γ a : ℝ} (M : 0<μ) (A : a≠0)
    {C : ℝ→ℝ} (H : QNonlinearIsotherm g γ a C) : qIsoDrive μ g γ C a=0 := by
  let b:=qFixBase g γ
  let x:=qFixedX g γ (a^2)
  have R : qThRad x=qTR g γ a := by change qThRad (qFixedX g γ (a^2))=_; rw [←H.centerControl]; exact H.radius
  have Hx : Real.exp (a^2*qThRadD x)=Real.exp (a^2*qFreeP g γ b x) := R
  have Z := mul_left_cancel₀ (pow_ne_zero 2 A) (Real.exp_injective Hx)
  have U : qThQ g γ b x=0 := sub_eq_zero.mpr Z.symm
  have B:= (qTh_readouts M g γ b a (C a)).2
  change qIsoDrive μ g γ C a=a^3*qThDrive g γ b (qIsoX C a) at B
  rw [B,H.centerControl]; change a^3*(-qThLead x*qThQ g γ b x)=0
  rw [U,mul_zero,mul_zero]

lemma actual_isotherm_observed_jets {μ : ℝ} (M : 0<μ) (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∀ C : ℝ→ℝ, QNonlinearIsotherm g γ a C →
      HasStrictDerivAt (qIsoAlpha C) (qIsoAlphaSlope g γ a) a ∧
      HasStrictDerivAt (qIsoDrive μ g γ C) (a^2*qIsoDriveCoeff g γ a) a := by
  let b:=qFixBase g γ
  have P:=(qFixedControls_tendsto g γ).eventually (qTh_chart_points g γ b)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds P,self_mem_nhdsWithin] with a S n
  have A : a≠0 := n
  intro C H
  have E:=H.centerControl
  have J:=(qTh_weighted_jet A E S.leading H.controls).1
  have V:=(qTh_weighted_jet A E S.drive H.controls).2
  have F : qIsoAlpha C=(fun t=>t*qThLead (qIsoX C t)) := funext fun t=>(qTh_readouts M g γ b t (C t)).1
  have G : qIsoDrive μ g γ C=(fun t=>t^3*qThDrive g γ b (qIsoX C t)) := funext fun t=>(qTh_readouts M g γ b t (C t)).2
  exact ⟨F ▸ J,G ▸ V⟩

lemma qIso_readout_C1 {μ g γ a : ℝ} (M : 0<μ) {C : ℝ→ℝ} (H : QNonlinearIsotherm g γ a C)
    (P : QThChartPoint g γ (qFixBase g γ) (qFixedX g γ (a^2))) :
    ContDiffAt ℝ 1 (qIsoAlpha C) a ∧ ContDiffAt ℝ 1 (qIsoDrive μ g γ C) a := by
  let b:=qFixBase g γ
  have X : ContDiffAt ℝ 1 (qIsoX C) a := (contDiffAt_id.pow 2).prodMk H.smooth
  have A:=P.leading; have B:=P.drive; rw [←H.centerControl] at A B
  have W:=contDiffAt_id.mul (A.comp a X)
  have J:=(contDiffAt_id.pow 3).mul (B.comp a X)
  have E : qIsoAlpha C=(fun t=>t*qThLead (qIsoX C t)) := funext fun t=>(qTh_readouts M g γ b t (C t)).1
  have F : qIsoDrive μ g γ C=(fun t=>t^3*qThDrive g γ b (qIsoX C t)) := funext fun t=>(qTh_readouts M g γ b t (C t)).2
  exact ⟨E ▸ W,F ▸ J⟩

/-- Local generic inverse of the physical mixed source. This is exact
for small nonzero j; only its derivative is a linear-response claim. -/
theorem actual_local_isothermal_source_response {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∃ C h : ℝ→ℝ, QNonlinearIsotherm g γ a C ∧ h 0=a ∧
      (∀ᶠ j : ℝ in 𝓝 0, qIsoDrive μ g γ C (h j)=j) ∧
      (∀ᶠ t : ℝ in 𝓝 a, h (qIsoDrive μ g γ C t)=t) ∧
      ContDiffAt ℝ 1 h 0 ∧ HasStrictDerivAt (qIsoAlpha C ∘ h) (qIsothermalSusceptibility g γ a) 0 := by
  have X:=(qFixedControls_tendsto g γ).eventually (qTh_chart_points g γ (qFixBase g γ))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds X,actual_nonlinear_isothermal_contour g γ,actual_isotherm_observed_jets M g γ,
    eventually_nhdsWithin_of_eventually_nhds (qIso_slope_positive G Y),self_mem_nhdsWithin] with a S U Z P n
  obtain ⟨C,H⟩:=U; obtain ⟨α,J⟩:=Z C H
  have A : a≠0 := n
  have N : a^2*qIsoDriveCoeff g γ a≠0 := mul_ne_zero (pow_ne_zero 2 A) P.2.ne'
  have B:=H.zeroDrive M A
  let h:=J.localInverse _ _ _ N
  have L : ∀ᶠ t : ℝ in 𝓝 a, h (qIsoDrive μ g γ C t)=t := J.eventually_left_inverse N
  have R:=J.eventually_right_inverse N; rw [B] at R
  have D:=J.to_localInverse N; rw [B] at D
  have O : h 0=a := B ▸ L.self_of_nhds
  have C1:=(qIso_readout_C1 M H S).2.to_localInverse (J.hasStrictFDerivAt_equiv N).hasFDerivAt one_ne_zero
  rw [B] at C1
  refine ⟨C,h,H,O,R,L,C1,?_⟩
  rw [←O] at α
  exact (α.comp 0 D).congr_deriv (by simp [qIsothermalSusceptibility,div_eq_mul_inv,O])

/-- The amplitude residue of the measured isothermal susceptibility. -/
theorem actual_ordered_isothermal_pole {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    Tendsto (fun a=>a^2*qIsothermalSusceptibility g γ a) (𝓝[≠]0) (𝓝 ((2*qCanonicalQuartic g γ)⁻¹)) := by
  obtain ⟨A,B⟩:=qIso_slope_limits g γ
  have V:=(A.div B (mul_ne_zero (by norm_num) (qCanonicalQuartic_pos G Y).ne')).mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℝ)))
  rw [one_div] at V; apply V.congr'
  filter_upwards [self_mem_nhdsWithin] with a n
  have N : a≠0 := n
  simp [qIsothermalSusceptibility,div_eq_mul_inv,mul_inv_rev,N,field]

#print axioms actual_local_isothermal_source_response
#print axioms actual_ordered_isothermal_pole
end
end AdS4CFT3.Scalar.Thermal
