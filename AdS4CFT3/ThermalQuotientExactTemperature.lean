import AdS4CFT3.ThermalQuotientCigarHorizon

/-! Temperature shift of the *exactly constrained* exterior, not merely
of a truncated background. The parameter s is the square of the source. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def qTemperaturePotential (g γ s:ℝ):ℝ:= -(9/8)*(qStatic 1+s*qThird g γ 1)^2+g/4*s*(qStatic 1+s*qThird g γ 1)^4
def qExactTemperature (g γ s:ℝ):ℝ:=2*Real.exp (-(s*qNormalizedLapse g γ s 1))*(1-γ*(s*qTemperaturePotential g γ s))
lemma qConical_matches (g γ a:ℝ):qConicalTemperature g γ (qTaylorScalar g γ a)=qExactTemperature g γ (a^2):=by
  unfold qConicalTemperature qExactTemperature;rw[exact_lapse_polynomial g γ a (right_mem_Icc.mpr zero_le_one)]
  unfold qPotential qTaylorScalar qTemperaturePotential;ring
lemma qOrigin_product {f:ℝ→ℝ}(F:DifferentiableAt ℝ f 0):HasDerivAt (fun s:ℝ=>s*f s) (f 0) 0:=by
  exact ((hasDerivAt_id (0:ℝ)).fun_mul F.hasDerivAt).congr_deriv (by simp)
theorem exact_fixed_area_temperature_jet (g γ:ℝ):HasDerivAt (qExactTemperature g γ) (qTemperatureCoeff γ) 0:=by
  have L:DifferentiableAt ℝ (fun s=>qNormalizedLapse g γ s 1) 0:=by unfold qNormalizedLapse;fun_prop
  have P:DifferentiableAt ℝ (qTemperaturePotential g γ) 0:=by unfold qTemperaturePotential;fun_prop
  apply (((qOrigin_product L).neg.exp.const_mul 2).fun_mul ((hasDerivAt_const 0 (1:ℝ)).sub ((qOrigin_product P).const_mul γ))).congr_deriv
  unfold qTemperatureCoeff qTemperaturePotential qNormalizedLapse;norm_num;ring

/-- Inverse-radius conical slope from the actual constrained radial metric
and its leading coefficient, with no zero of F anywhere in the outer region. -/
theorem exact_temperature_and_regular_exterior (g γ:ℝ)(G:0<γ):
    (∀ᶠ a:ℝ in 𝓝 0,∀u∈Ioo (0:ℝ) 1,0<qBlack (1/sqrt u) (qSolvedMass g γ (qTaylorScalar g γ a) u)) ∧
    (∀a:ℝ,Tendsto (fun u:ℝ=>Real.exp (-(qSolvedLapse γ (qTaylorScalar g γ a) u))*
      qBlack (1/sqrt u) (qSolvedMass g γ (qTaylorScalar g γ a) u)/(1/sqrt u-1))
      (𝓝[<](1:ℝ)) (𝓝 (qExactTemperature g γ (a^2)))) ∧
    HasDerivAt (qExactTemperature g γ) (qTemperatureCoeff γ) 0 ∧
    0<qTemperatureCoeff γ:=by
  refine ⟨small_seed_no_extra_horizon g γ G.le,fun a=>?_,exact_fixed_area_temperature_jet g γ,?_⟩
  · rw[←qConical_matches];exact conical_temperature_of_constraint_metric g γ (qTaylor_seed g γ a)
  · have P:=qStatic_pos zero_lt_one;exact lt_of_lt_of_le (by positivity) (fixed_area_temperature_bounds G).1
#print axioms exact_temperature_and_regular_exterior
end
end AdS4CFT3.Scalar.Thermal
