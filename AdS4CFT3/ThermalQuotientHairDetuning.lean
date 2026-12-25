import AdS4CFT3.ThermalQuotientHairRobin
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Prescribed physical mixed boundary coupling rather than a posteriori
matching. The inverse function theorem produces a source magnitude for
every small positive detuning d=κ_c−κ. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qDetuning (μ g γ s:ℝ):ℝ:=qCritical μ-qHairRobinS μ g γ s
lemma qDetuning_zero (μ g γ:ℝ):qDetuning μ g γ 0=0:=by rw[qDetuning,qHairRobinS_zero,sub_self]
lemma qDetuning_jet (μ g γ:ℝ):HasStrictDerivAt (qDetuning μ g γ) (qCanonicalQuartic g γ) 0:=by
  apply ((hasStrictDerivAt_const (0:ℝ) (qCritical μ)).sub (exact_robin_strict_jet μ g γ)).congr_deriv;ring
def qCondensateS (μ:ℝ){g γ:ℝ}(G:0≤g)(Y:0<γ):ℝ→ℝ:=(qDetuning_jet μ g γ).localInverse _ _ _ (qCanonicalQuartic_pos G Y).ne'
lemma qCondensate_inverse (μ:ℝ){g γ:ℝ}(G:0≤g)(Y:0<γ):∀ᶠ d:ℝ in 𝓝 0,qDetuning μ g γ (qCondensateS μ G Y d)=d:=by
  have H:=(qDetuning_jet μ g γ).eventually_right_inverse (qCanonicalQuartic_pos G Y).ne'
  rw[qDetuning_zero] at H;exact H
lemma qCondensate_left (μ:ℝ){g γ:ℝ}(G:0≤g)(Y:0<γ):∀ᶠ s:ℝ in 𝓝 0,qCondensateS μ G Y (qDetuning μ g γ s)=s:=(qDetuning_jet μ g γ).eventually_left_inverse (qCanonicalQuartic_pos G Y).ne'
lemma qCondensate_zero (μ:ℝ){g γ:ℝ}(G:0≤g)(Y:0<γ):qCondensateS μ G Y 0=0:=by have H:=(qCondensate_left μ G Y).self_of_nhds;rwa[qDetuning_zero] at H
lemma qCondensate_jet (μ:ℝ){g γ:ℝ}(G:0≤g)(Y:0<γ):HasStrictDerivAt (qCondensateS μ G Y) (qCanonicalQuartic g γ)⁻¹ 0:=by
  have H:=(qDetuning_jet μ g γ).to_localInverse (qCanonicalQuartic_pos G Y).ne';rw[qDetuning_zero] at H;exact H
lemma qCondensate_ratio (μ:ℝ){g γ:ℝ}(G:0≤g)(Y:0<γ):Tendsto (fun d:ℝ=>qCondensateS μ G Y d/d) (𝓝[≠]0) (𝓝 (qCanonicalQuartic g γ)⁻¹):=by
  have H:=(qCondensate_jet μ G Y).hasDerivAt.tendsto_slope_zero
  simpa[qCondensate_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using H
lemma qCondensate_sign (μ:ℝ){g γ:ℝ}(G:0≤g)(Y:0<γ):∀ᶠ d:ℝ in 𝓝[≠]0,(0<qCondensateS μ G Y d ↔ 0<d) ∧ (qCondensateS μ G Y d<0 ↔ d<0):=by
  have H:=(qCondensate_ratio μ G Y).eventually (Ioi_mem_nhds (inv_pos.mpr (qCanonicalQuartic_pos G Y)))
  filter_upwards[H] with d D;rcases div_pos_iff.mp (show 0<qCondensateS μ G Y d/d from D) with E|E <;> constructor <;> constructor <;> intro h <;> linarith[E.1,E.2]
def qHairAmplitude (μ:ℝ){g γ:ℝ}(G:0≤g)(Y:0<γ)(d:ℝ):ℝ:=sqrt (qCondensateS μ G Y d)
lemma qHairAmplitude_limit (μ:ℝ){g γ:ℝ}(G:0≤g)(Y:0<γ):Tendsto (qHairAmplitude μ G Y) (𝓝[>]0) (𝓝[>]0):=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · have H:=(qCondensate_jet μ G Y).hasDerivAt.continuousAt.tendsto;rw[qCondensate_zero] at H
    unfold qHairAmplitude;simpa[Function.comp_def] using (Real.continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.comp (H.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  · filter_upwards[(qCondensate_sign μ G Y).filter_mono (nhdsGT_le_nhdsNE 0),self_mem_nhdsWithin] with x X P using Real.sqrt_pos.mpr (X.1.mpr P)
lemma qHairAmplitude_square (μ:ℝ){g γ:ℝ}(G:0≤g)(Y:0<γ):∀ᶠ d:ℝ in 𝓝[>]0,qHairAmplitude μ G Y d^2=qCondensateS μ G Y d:=by
  filter_upwards[(qCondensate_sign μ G Y).filter_mono (nhdsGT_le_nhdsNE 0),self_mem_nhdsWithin] with x X P using Real.sq_sqrt ((X.1.mpr P).le)
theorem exact_prescribed_robin (μ:ℝ){g γ:ℝ}(G:0≤g)(Y:0<γ):∀ᶠ d:ℝ in 𝓝[>]0,qHairRobinS μ g γ (qHairAmplitude μ G Y d^2)=qCritical μ-d:=by
  filter_upwards[(qCondensate_inverse μ G Y).filter_mono nhdsWithin_le_nhds,qHairAmplitude_square μ G Y] with d D S
  rw[S];unfold qDetuning at D;linarith
theorem amplitude_square_root_law (μ:ℝ){g γ:ℝ}(G:0≤g)(Y:0<γ):Tendsto (fun d:ℝ=>qHairAmplitude μ G Y d/sqrt d) (𝓝[>]0) (𝓝 (1/sqrt (qCanonicalQuartic g γ))):=by
  have H:=(Real.continuous_sqrt.continuousAt (x:=(qCanonicalQuartic g γ)⁻¹)).tendsto.comp ((qCondensate_ratio μ G Y).mono_left (nhdsGT_le_nhdsNE 0))
  apply (show Tendsto (fun d:ℝ=>sqrt (qCondensateS μ G Y d/d)) (𝓝[>]0) (𝓝 (1/sqrt (qCanonicalQuartic g γ))) by simpa[Function.comp_def,Real.sqrt_inv,one_div] using H).congr'
  filter_upwards[(qCondensate_sign μ G Y).filter_mono (nhdsGT_le_nhdsNE 0),self_mem_nhdsWithin] with d S D;exact Real.sqrt_div (le_of_lt (S.1.mpr D)) _
theorem hair_pair (g γ a:ℝ):qHairR g γ (-a)=qHairR g γ a ∧ qHairSolution g γ (-a)= -qHairSolution g γ a:=by
  constructor
  · simp[qHairR,qHairParam]
  · funext u;unfold qHairSolution qHairField qFromRatio qHairH;change _= -(qStatic u*(a*qHExt _ _ u));rw[neg_sq];ring
#print axioms exact_prescribed_robin
#print axioms amplitude_square_root_law
end
end AdS4CFT3.Scalar.Thermal
