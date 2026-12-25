import AdS4CFT3.ThermalHairLevelResponse
import AdS4CFT3.ThermalHairRedshiftUV

/-!
# Actual Jacobi reference on the varying-radius fixed-κ solution

The background below is the *original* thermal branch qTR/qTY/qTC.
Only the perturbation uses the fixed-area transverse family; the
operator and its coefficients are identified with the original
physical metric, mass and scalar at the same point.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

/-- A ground-state reference theorem for any positive-radius physical
curve at fixed horizon, with one checkable compact positivity bound. -/
theorem qStation_stability_reference {μ g γ R a : ℝ} {c : ℝ→ℝ} {y : ℝ→QSY}
    (U : 0<μ) (Y : γ≠0) (P : QHairPath g γ (fun _ => R) id c y a)
    (ON : ∀ᶠ s : ℝ in 𝓝 a, QOnPath g γ (fun _ => R) id c y s)
    (J : DifferentiableAt ℝ (qStationZ y) a) (N : ∀ r, R≤r → 0<qPDot (qStationV R y) a r) :
    QBFStabilityReference R μ (qStationRedshift γ R y a) (qStationBlack g γ R c y a)
      (qStationU g γ R c y a) (qPDot (qStationV R y) a)
      ⟨qBFAlpha R 1,qBFBeta R μ 1 (deriv (qStationZ y) a)⟩ := by
  have A := ON.self_of_nhds
  have H := qAreal_principal_regular A
  have G : qBFAlpha R 1≠0 := mul_ne_zero (Real.rpow_pos_of_pos P.radius _).ne' one_ne_zero
  refine ⟨U,G,qStation_tangent_BF P.radius U J,actual_fixed_radius_master Y P ON,
    fun r h => (N r h.le).ne',fun r h => (H.1 r h).le,H.2,qAreal_jacobi_cont A,
    qStation_tangent_slope_cont P.radius J,?_,?_⟩
  · obtain ⟨C,F⟩ := qHairPath_uvGeometry P U
    exact bf_areal_principal_trace A U (qRaw_pull_BF P.radius U a (y a).1) C F
  · obtain ⟨df,T,Z⟩ := qStation_tangent_horizon P.radius J
    have C := qWPL_limitH (b:=a) (R:=fun _ => R) (a:=id) γ y P.radius
    have e := Real.continuous_exp.continuousAt.tendsto.comp C.neg
    exact ⟨_,_,df,(N R le_rfl).ne',e,qWPM_black_limitH (b:=a) (R:=fun _ => R) (a:=id)
      (c:=c) g γ y P.radius,T,Z⟩

def qThermalHessianD (g γ a r : ℝ) := Real.exp (-(qWPL γ (qTR g γ) id (qTY g γ) a r))

def qThermalHessianF (g γ a : ℝ) := qAF (qWPM g γ (qTR g γ) id (qTC g γ) (qTY g γ) a)

def qThermalHessianPhi (g γ a : ℝ) := qWPV (qTR g γ) id (qTY g γ) a

def qThermalHessianU (g γ a : ℝ) :=
  qBFJacobiPotential γ (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianPhi g γ a)
    (fun r => qBFQuarticCurvature g (qThermalHessianPhi g γ a r))

def qThermalNeutral (g γ a : ℝ) :=
  qPDot (qStationV (qTR g γ a) (qLevelY g γ a)) a

/-- Identification at the central equilibrium is pointwise in r
and therefore also identifies the full differentiated Jacobi potential. -/
lemma qThermal_transverse_center {a : ℝ} (N : a≠0) (g γ : ℝ) :
    qStationRedshift γ (qTR g γ a) (qLevelY g γ a) a=qThermalHessianD g γ a ∧
    qStationBlack g γ (qTR g γ a) (qLevelC g γ a) (qLevelY g γ a) a=qThermalHessianF g γ a ∧
    qStationU g γ (qTR g γ a) (qLevelC g γ a) (qLevelY g γ a) a=qThermalHessianU g γ a := by
  obtain ⟨C,V⟩ := qLevel_thermal_center N g γ
  have d : qStationRedshift γ (qTR g γ a) (qLevelY g γ a) a=qThermalHessianD g γ a := by
    funext r; unfold qStationRedshift qThermalHessianD qWPL qPVC; rw [V]
  have f : qStationBlack g γ (qTR g γ a) (qLevelC g γ a) (qLevelY g γ a) a=qThermalHessianF g γ a := by
    unfold qStationBlack qStationM qThermalHessianF qWPM qWarp qPMC qPM0 qPVC; rw [C,V]
  have v : qStationV (qTR g γ a) (qLevelY g γ a) a=qThermalHessianPhi g γ a := by
    unfold qStationV qThermalHessianPhi qWPV qWarp qPVC; rw [V]
  exact ⟨d,f,by unfold qStationU qThermalHessianU; rw [d,f,v]⟩

/-- The original physical finite-hair thermal solution has a nodeless
regular fully coupled Jacobi reference with determined BF traces. -/
theorem actual_thermal_jacobi_reference {μ γ : ℝ} (U : 0<μ) (Y : γ≠0) (g : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, QBFStabilityReference (qTR g γ a) μ (qThermalHessianD g γ a)
      (qThermalHessianF g γ a) (qThermalHessianU g γ a) (qThermalNeutral g γ a) (qLevelTrace μ g γ a) := by
  filter_upwards [actual_fixed_boundary_transverse_path g γ,qLevelProfile_jet g γ,
    thermal_transverse_nodeless g γ,self_mem_nhdsWithin] with a P J N A
  have K := qStation_stability_reference U Y P.1 P.2 J.differentiableAt N
  obtain ⟨d,f,v⟩ := qThermal_transverse_center (show a≠0 from A) g γ
  rw [d,f,v] at K; exact K

/-- Nondegeneracy of the radial principal coefficient throughout the
original thermal exterior; no positive lower bound at the horizon is
claimed. -/
theorem qThermalHessian_principal_positive (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ r, qTR g γ a<r →
      0<qBFJacobiPrincipal (qThermalHessianD g γ a) (qThermalHessianF g γ a) r := by
  filter_upwards [qThermal_path g γ] with a P
  exact (qAreal_principal_regular P.2.self_of_nhds).1

#print axioms qStation_stability_reference
#print axioms actual_thermal_jacobi_reference
end
end AdS4CFT3.Scalar.Thermal
