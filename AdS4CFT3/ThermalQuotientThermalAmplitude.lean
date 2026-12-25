import AdS4CFT3.ThermalQuotientFixedThermalCurve
/-! At fixed physical κc, every sufficiently small prescribed cooling
d=2−4πT selects a nonzero source amplitude, with its exact square-root
coefficient calculated from bulk radial integrals. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section
def qTauDetune (g γ s:ℝ):ℝ:=2-qFixedTau g γ s
lemma qTauDetune_zero (g γ:ℝ):qTauDetune g γ 0=0:=by rw[qTauDetune,qFixedTau_zero,sub_self]
lemma qTauDetune_jet (g γ:ℝ):HasStrictDerivAt (qTauDetune g γ) (qThermalSteep g γ) 0:=by
  apply ((hasStrictDerivAt_const (0:ℝ) (2:ℝ)).sub (fixed_thermal_tangent g γ)).congr_deriv;ring
def qThermCondS {g γ:ℝ}(G:0≤g)(Y:0<γ):ℝ→ℝ:=(qTauDetune_jet g γ).localInverse _ _ _ (qThermalSteep_positive G Y).ne'
lemma qThermCond_inverse {g γ:ℝ}(G:0≤g)(Y:0<γ):∀ᶠ d:ℝ in 𝓝 0,qTauDetune g γ (qThermCondS G Y d)=d:=by
  have H:=(qTauDetune_jet g γ).eventually_right_inverse (qThermalSteep_positive G Y).ne'
  rw[qTauDetune_zero] at H;exact H
lemma qThermCond_left {g γ:ℝ}(G:0≤g)(Y:0<γ):∀ᶠ s:ℝ in 𝓝 0,qThermCondS G Y (qTauDetune g γ s)=s:=(qTauDetune_jet g γ).eventually_left_inverse (qThermalSteep_positive G Y).ne'
lemma qThermCond_zero {g γ:ℝ}(G:0≤g)(Y:0<γ):qThermCondS G Y 0=0:=by have H:=(qThermCond_left G Y).self_of_nhds;rwa[qTauDetune_zero] at H
lemma qThermCond_jet {g γ:ℝ}(G:0≤g)(Y:0<γ):HasStrictDerivAt (qThermCondS G Y) (qThermalSteep g γ)⁻¹ 0:=by
  have H:=(qTauDetune_jet g γ).to_localInverse (qThermalSteep_positive G Y).ne';rw[qTauDetune_zero] at H;exact H
lemma qThermCond_ratio {g γ:ℝ}(G:0≤g)(Y:0<γ):Tendsto (fun d:ℝ=>qThermCondS G Y d/d) (𝓝[≠]0) (𝓝 (qThermalSteep g γ)⁻¹):=by
  have H:=(qThermCond_jet G Y).hasDerivAt.tendsto_slope_zero
  simpa[qThermCond_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using H
lemma qThermCond_sign {g γ:ℝ}(G:0≤g)(Y:0<γ):∀ᶠ d:ℝ in 𝓝[≠]0,(0<qThermCondS G Y d ↔ 0<d) ∧ (qThermCondS G Y d<0 ↔ d<0):=by
  have H:=(qThermCond_ratio G Y).eventually (Ioi_mem_nhds (inv_pos.mpr (qThermalSteep_positive G Y)))
  filter_upwards[H] with d D;rcases div_pos_iff.mp (show 0<qThermCondS G Y d/d from D) with E|E <;> constructor <;> constructor <;> intro h <;> linarith[E.1,E.2]
def qThermAmplitude {g γ:ℝ}(G:0≤g)(Y:0<γ)(d:ℝ):ℝ:=sqrt (qThermCondS G Y d)
lemma qThermAmplitude_limit {g γ:ℝ}(G:0≤g)(Y:0<γ):Tendsto (qThermAmplitude G Y) (𝓝[>]0) (𝓝[>]0):=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · have H:=(qThermCond_jet G Y).hasDerivAt.continuousAt.tendsto;rw[qThermCond_zero] at H
    unfold qThermAmplitude;simpa[Function.comp_def] using (Real.continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.comp (H.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  · filter_upwards[(qThermCond_sign G Y).filter_mono (nhdsGT_le_nhdsNE 0),self_mem_nhdsWithin] with x X P using Real.sqrt_pos.mpr (X.1.mpr P)
lemma qThermAmplitude_square {g γ:ℝ}(G:0≤g)(Y:0<γ):∀ᶠ d:ℝ in 𝓝[>]0,qThermAmplitude G Y d^2=qThermCondS G Y d:=by
  filter_upwards[(qThermCond_sign G Y).filter_mono (nhdsGT_le_nhdsNE 0),self_mem_nhdsWithin] with x X P using Real.sq_sqrt ((X.1.mpr P).le)
theorem exact_prescribed_temperature {g γ:ℝ}(G:0≤g)(Y:0<γ):∀ᶠ d:ℝ in 𝓝[>]0,qFixedTau g γ (qThermAmplitude G Y d^2)=2-d:=by
  filter_upwards[(qThermCond_inverse G Y).filter_mono nhdsWithin_le_nhds,qThermAmplitude_square G Y] with d D S
  rw[S];unfold qTauDetune at D;linarith
theorem thermal_square_root_law {g γ:ℝ}(G:0≤g)(Y:0<γ):Tendsto (fun d:ℝ=>qThermAmplitude G Y d/sqrt d) (𝓝[>]0) (𝓝 (1/sqrt (qThermalSteep g γ))):=by
  have H:=(Real.continuous_sqrt.continuousAt (x:=(qThermalSteep g γ)⁻¹)).tendsto.comp ((qThermCond_ratio G Y).mono_left (nhdsGT_le_nhdsNE 0))
  apply (show Tendsto (fun d:ℝ=>sqrt (qThermCondS G Y d/d)) (𝓝[>]0) (𝓝 (1/sqrt (qThermalSteep g γ))) by simpa[Function.comp_def,Real.sqrt_inv,one_div] using H).congr'
  filter_upwards[(qThermCond_sign G Y).filter_mono (nhdsGT_le_nhdsNE 0),self_mem_nhdsWithin] with d S D;exact Real.sqrt_div (le_of_lt (S.1.mpr D)) _
#print axioms exact_prescribed_temperature
#print axioms thermal_square_root_law
end
end AdS4CFT3.Scalar.Thermal
