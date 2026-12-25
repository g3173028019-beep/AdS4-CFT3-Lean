import AdS4CFT3.ThermalHairShearIngoing
import AdS4CFT3.ThermalHairShearTransferSystem
import AdS4CFT3.ThermalHairHorizonMemory
import AdS4CFT3.ThermalHairThermalJacobiReference
import AdS4CFT3.ThermalHairJostPhysicalBFAnalytic

/-!
# Radial coefficients on the original compact-horizon ordered backgrounds

The lapse, optical clock, surface-gravity slope and its horizon limit
are recovered from the original areal Einstein–scalar equations and
the actual compact-branch tip data. The harmless shear conjugation
does not assume target-mode regularity or a prescribed reference wave.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

theorem qShear_geometry_of_ekg {g γ R H V P : ℝ} {M χ φ : ℝ→ℝ}
    (A : QArealExterior g γ R M χ φ) (T : QHairyPhysicalTip R H V P M χ φ)
    (K : 0<Real.exp (-H)*qBFHorizonGradient γ R (qPotential g V)) :
    let D:=fun r=>Real.exp (-(χ r)); let F:=qAF M; let S:=qArealSpeed D F
    Shear.ArealData R (Real.exp (-H)*qBFHorizonGradient γ R (qPotential g V)) (Real.exp (-H))
      D S (qArealTortoise R D F) := by
  let D:=fun r=>Real.exp (-(χ r))
  let S:=qArealSpeed D (qAF M)
  have W:=qChar_normal_geometry_of_ekg A T
  have Dc:ContinuousOn D (Ioi R):=fun r p=>(A.lapse r p).neg.exp.continuousAt.continuousWithinAt
  have Dt:Tendsto D (𝓝[>]R) (𝓝 (Real.exp (-H))):=Real.continuous_exp.continuousAt.tendsto.comp T.lapse.neg
  have s (r : ℝ) (e : R<r) : HasDerivAt S (qHairySpeedSlope g γ M χ φ r) r:=qHairy_speed_slope_jet A e
  have sc:ContinuousOn (qHairySpeedSlope g γ M χ φ) (Ioi R):=by
    intro r p
    exact ((A.lapse r p).neg.exp.continuousAt.mul ((qMetricF_second A p).continuousAt.sub
      ((qMetricC_second A p).continuousAt.mul (qMetricF_jet A p).continuousAt))).continuousWithinAt
  refine ⟨⟨A.radius,K,W.optical.continuous,W.optical.positive,W.normal,Dc,Dt,fun r p=>qArealTortoise_jet W.optical p⟩,
    fun r p=>(s r p).differentiableAt,sc.congr (fun r p=>(s r p).deriv),?_⟩
  exact (qHairy_speed_slope_tip A T).congr' ((show ∀ᶠ r in 𝓝[>]R,r∈Ioi R from self_mem_nhdsWithin).mono (fun r p=>(s r p).deriv.symm))

def qOrderedHorizonLapse (g γ a : ℝ) :=
  Real.exp (-(qSolvedLapse γ (qPVC id (qTY g γ) a) 1))

theorem actual_ordered_shear_geometry (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,Shear.ArealData (qTR g γ a) (4*Real.pi*qMatchedTemperature g γ a) (qOrderedHorizonLapse g γ a)
      (qThermalHessianD g γ a) (qArealSpeed (qThermalHessianD g γ a) (qThermalHessianF g γ a))
      (qArealTortoise (qTR g γ a) (qThermalHessianD g γ a) (qThermalHessianF g γ a)) := by
  filter_upwards [qThermal_path g γ,actual_ordered_surface_gravity g γ,actual_ordered_positive_temperature g γ] with a P N temp
  have r:=P.1.radius
  have T:QHairyPhysicalTip (qTR g γ a) _ _ _ _ _ _ :=
    ⟨qWPL_limitH (a:=id) γ (qTY g γ) r,qWPM_black_limitH (a:=id) (c:=qTC g γ) g γ (qTY g γ) r,
     qWPV_value_limitH (a:=id) (qTY g γ) r,qWPV_deriv_limitH (a:=id) (qTY g γ) r⟩
  have W:=qChar_normal_geometry_of_ekg P.2.self_of_nhds T
  have eq:=tendsto_nhds_unique W.normal N.normal
  rw [←eq]
  exact qShear_geometry_of_ekg P.2.self_of_nhds T (eq ▸ (show 0<4*Real.pi*qMatchedTemperature g γ a by positivity))

theorem actual_ordered_shear_AdS_end {γ : ℝ} (Y : γ≠0) (g : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,Shear.AdSEnd (qTR g γ a) (qThermalHessianD g γ a)
      (qArealSpeed (qThermalHessianD g γ a) (qThermalHessianF g γ a)) := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (actual_ordered_shear_geometry g γ),
    eventually_nhdsWithin_of_eventually_nhds (qThermal_path g γ),actual_thermal_jacobi_reference zero_lt_one Y g] with a G P ref
  obtain ⟨L,_⟩:=qHairPath_uvGeometry P.1 zero_lt_one
  have U:=Real.continuous_exp.continuousAt.tendsto.comp L.neg
  refine ⟨G.optical.radius,G.optical.speed,G.optical.positive,G.optical.potential,qJost_reference_unit_clock ref,?_⟩
  change Tendsto (fun r=>Real.exp (-(qWPL γ (qTR g γ) id (qTY g γ) a r))) _ _
  simpa only [neg_zero,Real.exp_zero,Function.comp_def] using U

#print axioms actual_ordered_shear_geometry
#print axioms actual_ordered_shear_AdS_end
end AdS4CFT3.Scalar.Thermal
