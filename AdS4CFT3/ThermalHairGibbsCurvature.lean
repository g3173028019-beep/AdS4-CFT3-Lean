import AdS4CFT3.ThermalHairIsothermalSusceptibility
import AdS4CFT3.ThermalHairSourcedFirstLaw

/-!
# Isothermal susceptibility is the curvature of a finite Gibbs potential

The variable is the external mixed source j, not a reparametrization of
the zero-source cooling curve. The potential uses C43's finite bulk
energy, horizon entropy and the Legendre term −jα. We prove an actual
second derivative even though the full bulk IFT only gives C¹ fields:
the first law holds on a neighborhood and its first derivative reduces
to the C¹ boundary observable −α.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qPhysicalSourceGibbs (μ g γ a : ℝ) (C h : ℝ→ℝ) (j : ℝ) :=
  qHairDrivenPotential μ γ (qFixedTau g γ (a^2)/(4*Real.pi)) (qCritical μ)
    (qIsoR C) id (qIsoY g γ (qFixBase g γ) C) (h j)

lemma qIsoFirst_germ {μ g γ a : ℝ} {C : ℝ→ℝ} (M : 0<μ) (Y : γ≠0)
    (H : QNonlinearIsotherm g γ a C) (P : QThChartPoint g γ (qFixBase g γ) (qFixedX g γ (a^2))) :
    ∀ᶠ t : ℝ in 𝓝 a, HasDerivAt (qPhysicalSourceGibbs μ g γ a C id)
      (-(qIsoAlpha C t)*deriv (qIsoDrive μ g γ C) t) t := by
  filter_upwards [H.regular_germ P,(qIso_readout_C1 M H P).2.eventually (by decide)] with t K D
  obtain ⟨HP,ON,T⟩:=K
  have J:=physical_driven_potential_variation (Tb:=qFixedTau g γ (a^2)/(4*Real.pi))
    HP ON M Y (D.differentiableAt one_ne_zero)
  rw [T,sub_self,zero_mul,zero_sub] at J
  exact J.congr_deriv (by change -(qIsoAlpha C t*deriv (qIsoDrive μ g γ C) t)=_; ring)

lemma qIsoGibbs_source_jet {μ g γ a : ℝ} {C h : ℝ→ℝ} (M : 0<μ) (Y : γ≠0)
    (H : QNonlinearIsotherm g γ a C) (P : QThChartPoint g γ (qFixBase g γ) (qFixedX g γ (a^2)))
    (Z : h 0=a) (S : ∀ᶠ j : ℝ in 𝓝 0, qIsoDrive μ g γ C (h j)=j)
    (D : ContDiffAt ℝ 1 h 0) :
    ∀ᶠ j : ℝ in 𝓝 0, HasDerivAt (qPhysicalSourceGibbs μ g γ a C h) (-(qIsoAlpha C (h j))) j := by
  have L:=D.continuousAt.tendsto; rw [Z] at L
  have R := (qIso_readout_C1 M H P).2
  filter_upwards [L.eventually (qIsoFirst_germ M Y H P),L.eventually (R.eventually (by decide)),
    D.eventually (by decide),eventually_eventually_nhds.mpr S] with j F A B W
  have X:=(B.differentiableAt one_ne_zero).hasDerivAt
  have V:=(A.differentiableAt one_ne_zero).hasDerivAt.comp j X
  have I:=(hasDerivAt_id' j).congr_of_eventuallyEq W
  have E:=V.unique I
  apply (F.comp j X).congr_deriv
  linear_combination -(qIsoAlpha C (h j))*E

/-- A local source response with both the first and the second
thermodynamic derivatives of the finite on-shell generating function. -/
theorem actual_isothermal_gibbs_susceptibility {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∃ C h : ℝ→ℝ, QNonlinearIsotherm g γ a C ∧ h 0=a ∧
      (∀ᶠ j : ℝ in 𝓝 0, qIsoDrive μ g γ C (h j)=j) ∧
      (∀ᶠ j : ℝ in 𝓝 0, HasDerivAt (qPhysicalSourceGibbs μ g γ a C h) (-(qIsoAlpha C (h j))) j) ∧
      HasDerivAt (deriv (qPhysicalSourceGibbs μ g γ a C h)) (-(qIsothermalSusceptibility g γ a)) 0 ∧
      deriv (deriv (qPhysicalSourceGibbs μ g γ a C h)) 0<0 := by
  have X:=(qFixedControls_tendsto g γ).eventually (qTh_chart_points g γ (qFixBase g γ))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds X,actual_local_isothermal_source_response M G Y,
    eventually_nhdsWithin_of_eventually_nhds (qIso_slope_positive G Y),self_mem_nhdsWithin] with a P V W n
  obtain ⟨C,h,H,Z,S,_,D,B⟩:=V
  have T:=qIsoGibbs_source_jet M Y.ne' H P Z S D
  have J : HasDerivAt (deriv (qPhysicalSourceGibbs μ g γ a C h)) (-(qIsothermalSusceptibility g γ a)) 0 :=
    B.hasDerivAt.neg.congr_of_eventuallyEq (T.mono fun _ K=>K.deriv)
  refine ⟨C,h,H,Z,S,T,J,?_⟩
  rw [J.deriv]; apply neg_neg_of_pos
  exact div_pos W.1 (mul_pos (sq_pos_of_ne_zero (show a≠0 from n)) W.2)

#print axioms actual_isothermal_gibbs_susceptibility
end
end AdS4CFT3.Scalar.Thermal
