import AdS4CFT3.ThermalHairJostAnalyticSeed
import AdS4CFT3.ThermalHairJostBFMatching
import AdS4CFT3.ThermalHairJostHolomorphicUV

/-!
# Holomorphic boundary scattering coefficients of the physical Jost solution

The frequency lives in the right Laplace half-plane. A fixed analytic
horizon amplitude gives an analytic family of complex BF source and
response coefficients, derived from the *global* solution on the hairy
background. No divergent raw UV value is differentiated in frequency.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter MeasureTheory
open scoped Topology

variable {R k U0 : ℝ} {S U τ : ℝ→ℝ} {f : ℝ→ℂ} {α β : ℂ}
abbrev outgoingField (G : Background R k U0 S U τ) (a z : ℂ) :=
  staticField z τ (selected G a z)
def quotientData (G : Background R k U0 S U τ) (a : ℂ) (f : ℝ→ℂ) (z : ℂ) :=
  limUnder atTop (quotient f (outgoingField G a z))
def currentData (G : Background R k U0 S U τ) (a : ℂ) (f : ℝ→ℂ) (z : ℂ) :=
  limUnder atTop (bracket S f (outgoingField G a z))
def sourceData (G : Background R k U0 S U τ) (a : ℂ) (f : ℝ→ℂ) (α z : ℂ) :=
  α*quotientData G a f z
def responseData (G : Background R k U0 S U τ) (a : ℂ) (f : ℝ→ℂ) (α β z : ℂ) :=
  β*quotientData G a f z-currentData G a f z/α

lemma finite_transfer_analytic (G : Background R k U0 S U τ) (a : ℂ) (f : ℝ→ℂ)
    {v : ℂ} (pos : 0<v.re) {r : ℝ} (rx : R<r) :
    AnalyticAt ℂ (fun z=>state (quotient f (outgoingField G a z)) (bracket S f (outgoingField G a z)) r) v := by
  have q:AnalyticAt ℂ (fun z=>quotient f (outgoingField G a z) r) v:=
    (static_selected_analytic G a pos rx).div_const
  have j:AnalyticAt ℂ (fun z=>bracket S f (outgoingField G a z) r) v:=
    (analyticAt_const.fun_mul (momentum_selected_analytic G a pos rx)).fun_sub
      ((static_selected_analytic G a pos rx).fun_mul analyticAt_const)
  exact q.prod j

lemma beta_frequency (S : ℝ→ℝ) (f : ℝ→ℂ) (z : ℂ) (x : ℝ) :
    betaCoeff S (z^2) f x=z^2*betaCoeff S 1 f x := by unfold betaCoeff; ring

/-- A common integrable scattering envelope that still applies when the
frequency window touches the imaginary axis. -/
theorem bounded_transfer_family (G : Background R k U0 S U τ) (F : StaticWave R 0 S U f)
    (nonvan : ∀ x,R<x → f x≠0) (V : Tendsto (fun x : ℝ=>S x/x^2) atTop (𝓝 1))
    (H : BFTrace f α β) (N : α≠0) (a : ℂ) {Ω : Set ℂ} {Z : ℝ}
    (B : ∀ z∈Ω,0≤z.re ∧ ‖z‖≤Z) : ∃ d : ℝ,∃ cap : ℝ→ℝ,R<d ∧
    (∀ z∈Ω,Transfer d (alphaCoeff S f) (betaCoeff S (z^2) f)
      (quotient f (outgoingField G a z)) (bracket S f (outgoingField G a z))) ∧
    (∀ x,0≤cap x) ∧ IntegrableOn cap (Ioi d) ∧
    ∀ z∈Ω,∀ x,d<x → coeffCap (alphaCoeff S f) (betaCoeff S (z^2) f) x≤cap x := by
  obtain ⟨d,rd,IA,IB⟩:=coefficient_integrability (L:=1) G F nonvan V H N
  let cap:=fun x=>‖alphaCoeff S f x‖+Z^2*‖betaCoeff S 1 f x‖
  let A:=fun _ : ℂ=>alphaCoeff S f
  let Bc:=fun z : ℂ=>betaCoeff S (z^2) f
  let Y:=fun z=>quotient f (outgoingField G a z)
  let J:=fun z=>bracket S f (outgoingField G a z)
  have T (z : ℂ) (hz : z∈Ω) : Transfer d (A z) (Bc z) (Y z) (J z):=by
    have p:0≤z.re:=(B z hz).1
    have Q:StaticWave R (z^2) S U (outgoingField G a z):=(selected_spec G a p).2.static G
    obtain ⟨C,D⟩:=G.coeff_cont F nonvan (z^2)
    refine ⟨fun x h=>quotient_jet G Q F (rd.trans h) (nonvan x (rd.trans h)),
      fun x h=>bracket_jet Q F (rd.trans h) (nonvan x (rd.trans h)),C.mono (Ioi_subset_Ioi rd.le),
      D.mono (Ioi_subset_Ioi rd.le),IA,?_⟩
    apply IntegrableOn.congr_fun (show IntegrableOn (fun x=>z^2*betaCoeff S 1 f x) (Ioi d) volume from IB.const_mul (z^2)) _ measurableSet_Ioi
    intro x _; exact (beta_frequency S f z x).symm
  have C0:∀ x,0≤cap x:=fun x=>add_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))
  have CI:IntegrableOn cap (Ioi d):=IA.norm.add (IB.norm.const_mul (Z^2))
  have compare (z : ℂ) (hz : z∈Ω) (x : ℝ) (_ : d<x) : coeffCap (A z) (Bc z) x≤cap x:=by
    simp only [coeffCap,A,Bc,beta_frequency,norm_mul,norm_pow,cap]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (B z hz).2 2) (norm_nonneg _)) _
  exact ⟨d,cap,rd,T,C0,CI,compare⟩

theorem analytic_connection_data (G : Background R k U0 S U τ) (F : StaticWave R 0 S U f)
    (nonvan : ∀ x,R<x → f x≠0) (V : Tendsto (fun x : ℝ=>S x/x^2) atTop (𝓝 1))
    (H : BFTrace f α β) (N : α≠0) (a : ℂ) {v : ℂ} (pos : 0<v.re) :
    AnalyticAt ℂ (fun z=>(quotientData G a f z,currentData G a f z)) v := by
  let Ω:=Metric.ball v 1 ∩ {z : ℂ | 0<z.re}
  have O:IsOpen Ω:=Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have ov:v∈Ω:=⟨Metric.mem_ball_self zero_lt_one,pos⟩
  let Z:=‖v‖+1
  have Z0:0≤Z:=by dsimp [Z]; positivity
  have B:∀ z∈Ω,‖z‖≤Z:=by
    intro z h; exact (norm_le_norm_sub_add z v).trans (by
      have e:‖z-v‖<1:=by simpa only [Metric.mem_ball,dist_eq_norm] using h.1
      dsimp only [Z]; linarith)
  obtain ⟨d,cap,rd,T,C0,CI,compare⟩:=bounded_transfer_family G F nonvan V H N a
    (Ω:=Ω) (fun z hz=>⟨(show 0<z.re from hz.2).le,B z hz⟩)
  apply holomorphic_transfer_constants O ov T C0 CI compare
  intro r e z hz
  exact (finite_transfer_analytic G a f hz.2 (rd.trans e)).differentiableAt.differentiableWithinAt

theorem bf_data_holomorphic (G : Background R k U0 S U τ) (F : StaticWave R 0 S U f)
    (nonvan : ∀ x,R<x → f x≠0) (V : Tendsto (fun x : ℝ=>S x/x^2) atTop (𝓝 1))
    (H : BFTrace f α β) (N : α≠0) (a : ℂ) {v : ℂ} (pos : 0<v.re) :
    AnalyticAt ℂ (sourceData G a f α) v ∧ AnalyticAt ℂ (responseData G a f α β) v := by
  have T:=analytic_connection_data G F nonvan V H N a pos
  have y:=analyticAt_fst.comp T
  have j:=analyticAt_snd.comp T
  exact ⟨analyticAt_const.fun_mul y,
    (analyticAt_const.fun_mul y).fun_sub j.div_const⟩

theorem bf_data_trace (G : Background R k U0 S U τ) (F : StaticWave R 0 S U f)
    (nonvan : ∀ x,R<x → f x≠0) (V : Tendsto (fun x : ℝ=>S x/x^2) atTop (𝓝 1))
    (H : BFTrace f α β) (N : α≠0) (a z : ℂ) (p : 0≤z.re) :
    BFTrace (outgoingField G a z) (sourceData G a f α z) (responseData G a f α β z) :=
  static_wave_strong_trace G F nonvan V H N ((selected_spec G a p).2.static G)

#print axioms bf_data_holomorphic
#print axioms bf_data_trace
end AdS4CFT3.Scalar.Thermal.Jost
