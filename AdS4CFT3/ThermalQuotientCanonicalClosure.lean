import AdS4CFT3.ThermalQuotientCanonicalMass
import AdS4CFT3.ThermalQuotientCanonicalDynamics

/-! Direct residual evaluation in one *exactly isothermal*, exactly
Einstein-constrained radius-changing family. All terms through cubic
order of the remaining nonlinear scalar equation cancel in the open
exterior. This does not assert a nonperturbative gravitating saddle. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qCF (g γ s u:ℝ):ℝ:=qStatic u+s*qCanonicalThird g γ u
def qCD (g γ s u:ℝ):ℝ:=deriv qStatic u+s*deriv (qCanonicalThird g γ) u
def qCDD (g γ s u:ℝ):ℝ:=deriv (deriv qStatic) u+s*deriv (deriv (qCanonicalThird g γ)) u
def qCLJ (g γ s u:ℝ):ℝ:=2*γ*u*(qCD g γ s u)^2
def qCMJ (g γ s t u:ℝ):ℝ:=s*qCLJ g γ s u*qCanMass g γ s t u-γ*qCanBare g γ s t u
def qCE (g γ s t c u:ℝ):ℝ:=qLinear (qCanonicalThird g γ) u+c*(qShapeLinear qStatic u+s*qShapeLinear (qCanonicalThird g γ) u)-
  (2*qCanMass g γ s t u+2*u*qCMJ g γ s t u)*qCD g γ s u-2*u*qCanMass g γ s t u*qCDD g γ s u-
  qCLJ g γ s u*(qP u+t*qShapeWeight u-2*u*s*qCanMass g γ s t u)*qCD g γ s u-g/4*u^(-(5/2):ℝ)*qCF g γ s u^3
def qCoupledDefect (g γ a t u:ℝ):ℝ:=qAreaKG g t (qAreaMass g γ t (qCanonicalField g γ a)) (qSolvedLapse γ (qCanonicalField g γ a)) (qCanonicalField g γ a) u
lemma qCan_slope_scaled (g γ a:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):deriv (qCanonicalField g γ a) u=a*qCD g γ (a^2) u:=by rw[(qCanField_d g γ a U).deriv,qCD];ring
lemma qCan_lapse_slope (g γ a:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):deriv (qSolvedLapse γ (qCanonicalField g γ a)) u=a^2*qCLJ g γ (a^2) u:=by
  rw[(qSolvedLapse_jet (qCanonicalField_seed g γ a) γ U).deriv,qSeedNorm,qCan_slope_scaled g γ a ⟨U.1,U.2.le⟩,qCLJ];ring
lemma qCan_mass_slope (g γ a t:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):deriv (qAreaMass g γ t (qCanonicalField g γ a)) u=a^2*qCMJ g γ (a^2) t u:=by
  have D:u∈Ioc (0:ℝ) 1:=⟨U.1,U.2.le⟩
  rw[(qAreaMass_jet g γ t (qCanonicalField_seed g γ a) U).deriv,qSeedNorm,qCan_slope_scaled g γ a D,qCanMass_scaled g γ a t D,qCanLocal_scaled g γ a t D,qCMJ,qCLJ];ring
lemma qDefect_factored (g γ a t c:ℝ)(T:t=a^2*c){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    qCoupledDefect g γ a t u=a^3*qCE g γ (a^2) t c u:=by
  have D:u∈Ioc (0:ℝ) 1:=⟨U.1,U.2.le⟩
  have V:=qCanonicalField_seed g γ a
  rw[qCoupledDefect,qAreaKG_eval g t U.1 (qAreaMass_jet g γ t V U).differentiableAt (qSolvedLapse_jet V γ U).differentiableAt (qCanField_d2 g γ a U).differentiableAt]
  unfold qCE qLinear qShapeLinear
  rw[(qCanField_d2 g γ a U).deriv,(qCanField_d g γ a D).deriv,qCan_mass_slope g γ a t U,qCan_lapse_slope g γ a U,qCanMass_scaled g γ a t D]
  unfold qCanonicalField qMix qCF qCD qCDD
  have Z:=qLinear_static U;unfold qLinear at Z
  rw[T];linear_combination a*Z
lemma qCE_cont (g γ:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):Continuous (fun p:(ℝ×ℝ)×ℝ=>qCE g γ p.1.1 p.1.2 p.2 u):=by
  have M:Continuous (fun p:(ℝ×ℝ)×ℝ=>qCanMass g γ p.1.1 p.1.2 u):=(qCanMass_cont g γ U).comp continuous_fst
  unfold qCE qCMJ qCLJ qCanBare qCF qCD qCDD;fun_prop (disch:=first | assumption)
lemma qCE_zero (g γ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):qCE g γ 0 0 (-(qTemperatureCoeff γ)/2) u=0:=by
  have D:u∈Ioc (0:ℝ) 1:=⟨U.1,U.2.le⟩
  have J:=canonical_sourced_equation g γ U;unfold qMetricLinear at J
  rw[(qMass_jet γ U).deriv,(qLapse_jet γ D).deriv] at J;unfold qMassLoad qNormSlope at J
  unfold qCE qCMJ qCLJ qCF qCD qCDD qCanBare;rw[qCanMass_zero g γ D];linear_combination J
lemma qCan_t_ratio (g γ:ℝ):Tendsto (fun s:ℝ=>qShapeShift (qCanR g γ s)/s) (𝓝[≠]0) (𝓝 (-(qTemperatureCoeff γ)/2)):=by
  have H:=qShapeShift_jet.comp_of_eq 0 (canonical_radius_jet g γ) ((qCanR_zero g γ).symm)
  have J:=H.tendsto_slope_zero
  convert J using 1
  · ext s;simp[qCanR_zero,qShapeShift,smul_eq_mul,div_eq_mul_inv,mul_comm]
  · ring_nf
theorem canonical_scalar_defect_cubic (g γ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    Tendsto (fun a:ℝ=>qCoupledDefect g γ a (qShapeShift (qCanR g γ (a^2))) u/a^3) (𝓝[≠]0) (𝓝 0):=by
  have S:Tendsto (fun a:ℝ=>a^2) (𝓝[≠]0) (𝓝[≠]0):=by
    apply tendsto_nhdsWithin_iff.mpr;constructor
    · simpa[Pi.pow_def] using ((continuous_id.pow 2).continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
    · filter_upwards[self_mem_nhdsWithin] with a A;exact pow_ne_zero 2 (show a≠0 from A)
  have P:Tendsto (fun a:ℝ=>a^2) (𝓝[≠]0) (𝓝 0):=S.mono_right nhdsWithin_le_nhds
  have A:Tendsto (fun a:ℝ=>qShapeShift (qCanR g γ (a^2))) (𝓝[≠]0) (𝓝 0):=by
    have J:=(qShapeShift_jet.comp_of_eq 0 (canonical_radius_jet g γ) ((qCanR_zero g γ).symm)).continuousAt.tendsto.comp P
    simpa[qCanR_zero,qShapeShift,Function.comp_def] using J
  have C:=(qCan_t_ratio g γ).comp S
  have H:=((qCE_cont g γ ⟨U.1,U.2.le⟩).continuousAt (x:=((0,0),-(qTemperatureCoeff γ)/2))).tendsto.comp ((P.prodMk_nhds A).prodMk_nhds C)
  apply (show Tendsto (fun a:ℝ=>qCE g γ (a^2) (qShapeShift (qCanR g γ (a^2))) (qShapeShift (qCanR g γ (a^2))/a^2) u) (𝓝[≠]0) (𝓝 0) by simpa [Function.comp_def,qCE_zero g γ U] using H).congr'
  filter_upwards[self_mem_nhdsWithin] with a N;have X:a≠0:=N
  rw[qDefect_factored g γ a _ (qShapeShift (qCanR g γ (a^2))/a^2) (by field_simp[X]) U];field_simp[X]
#print axioms qDefect_factored
#print axioms canonical_scalar_defect_cubic
end
end AdS4CFT3.Scalar.Thermal
