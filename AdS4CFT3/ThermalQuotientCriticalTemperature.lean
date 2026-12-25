import AdS4CFT3.ThermalQuotientHairDetuning
/-! Vacuum critical line at physical temperature, obtained by reading the
true regular BF solution at the nonunit Schwarzschild horizon, not by
identifying horizon radius and temperature. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qVacR (τ:ℝ):ℝ:=qHorizonRoot 3 τ
def qCriticalThermal (μ τ:ℝ):ℝ:=qRadiusRobin μ (qVacR τ)
lemma qVacR_positive (τ:ℝ):0<qVacR τ:=qHorizonRoot_pos (by norm_num)
lemma qVacR_law (τ:ℝ):3*qVacR τ-1/qVacR τ=τ:=qHorizonRoot_law (by norm_num)
lemma qVacR_two:qVacR 2=1:=by norm_num[qVacR,qHorizonRoot]
lemma qVacR_jet:HasDerivAt qVacR (1/4) 2:=by
  have I:=hasDerivAt_id' (2:ℝ);have D:=((I.fun_pow 2).add_const (4*3)).sqrt (by norm_num)
  apply ((I.fun_add D).div_const (2*3)).congr_deriv;norm_num
lemma qCriticalThermal_two (μ:ℝ):qCriticalThermal μ 2=qCritical μ:=by simp[qCriticalThermal,qVacR_two,qRadiusRobin,qRadiusSlopeTerm,qShapeShift,qCritical]
theorem vacuum_critical_slope (μ:ℝ):HasDerivAt (qCriticalThermal μ) (-(1+4*qShapeOverlap)/4) 2:=by
  apply ((physical_robin_radius_jet μ).comp_of_eq 2 qVacR_jet qVacR_two.symm).congr_deriv;ring
theorem vacuum_critical_mode {μ:ℝ}(M:0<μ):∀ᶠ τ:ℝ in 𝓝 2,
    let R:=qVacR τ;let t:=qShapeShift R
    3*R-1/R=τ ∧ DifferentiableAt ℝ (qRadiusField t) 1 ∧
    Tendsto (fun z:ℝ=>qRadiusField t z/(z^2)^(3/4:ℝ)+Real.log (μ*z/R)) (𝓝[>]0) (𝓝 (qCriticalThermal μ τ)) ∧
    ∀z∈Ioo (0:ℝ) 1,deriv (fun v=>qRadiusP t v*deriv (qRadiusField t) v) z+qRadiusQ z*qRadiusField t z=0:=by
  have T:=((qShapeShift_jet.comp_of_eq 2 qVacR_jet qVacR_two.symm).continuousAt.tendsto)
  have Z:qShapeShift (qVacR 2)=0:=by rw[qVacR_two,qShapeShift];norm_num
  change Tendsto (qShapeShift ∘ qVacR) _ (𝓝 (qShapeShift (qVacR 2))) at T;rw[Z] at T
  filter_upwards[T.eventually qRadiusSmall_eventually] with τ S
  refine ⟨qVacR_law τ,radius_field_regular S,?_,fun z P=>?_⟩
  · exact radius_branch_boundary_trace M (qVacR_positive τ) S
  · change deriv (fun x=>qRadiusP ((qShapeShift ∘ qVacR) τ) x*deriv (qRadiusField ((qShapeShift ∘ qVacR) τ)) x) z+_=0;rw[(radius_field_geometric_KG S P).deriv];change (-qRadiusQ z)*qRadiusField (qShapeShift (qVacR τ)) z+qRadiusQ z*qRadiusField (qShapeShift (qVacR τ)) z=0;ring
#print axioms vacuum_critical_slope
#print axioms vacuum_critical_mode
end
end AdS4CFT3.Scalar.Thermal
