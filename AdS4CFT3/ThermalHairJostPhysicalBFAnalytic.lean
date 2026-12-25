import AdS4CFT3.ThermalHairJostAnalyticConnection
import AdS4CFT3.ThermalHairJostPhysicalTraces

/-!
# Both canonical BF coefficients on the original Einstein–KG reference

This interface uses the original real, strongly subtracted stability
reference and the actual lapse times blackening factor. It takes no
boundary expansion, regular solution, or analytic boundary response
for the driven fluctuation as input. It transports both coefficients to
any positive subtraction scale, retaining their interior holomorphy.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

variable {R k U0 : ℝ} {D F U f τ : ℝ→ℝ} {x : QBFTrace}

lemma qJost_reference_unit_clock (T : QBFStabilityReference R 1 D F U f x) :
    Tendsto (fun r : ℝ=>D r*F r/r^2) atTop (𝓝 1) := by
  have A:=((T.metricTrace.mul ((tendsto_inv_atTop_zero.comp (qBFLog_toTop T.scale)).pow 2)).add_const 1)
  simp only [zero_mul,zero_add] at A
  apply A.congr'
  filter_upwards [(qBFLog_toTop T.scale).eventually (eventually_ne_atTop 0)] with r n
  dsimp only [Function.comp_apply]; field_simp [n]; ring

abbrev qJostSource (G : Jost.Background R k U0 (fun r=>D r*F r) U τ)
    (f : ℝ→ℝ) (x : QBFTrace) :=
  Jost.sourceData G 1 (qJostRealLift f) (x.source:ℂ)
abbrev qJostResponse (G : Jost.Background R k U0 (fun r=>D r*F r) U τ)
    (f : ℝ→ℝ) (x : QBFTrace) :=
  Jost.responseData G 1 (qJostRealLift f) (x.source:ℂ) (x.response:ℂ)
def qJostResponseAt (G : Jost.Background R k U0 (fun r=>D r*F r) U τ)
    (f : ℝ→ℝ) (x : QBFTrace) (μ : ℝ) (z : ℂ) :=
  qJostResponse G f x z+(qBFScaleShift 1 μ:ℂ)*qJostSource G f x z

theorem qJost_physical_BF_analytic (G : Jost.Background R k U0 (fun r=>D r*F r) U τ)
    (T : QBFStabilityReference R 1 D F U f x) (μ : ℝ) {v : ℂ} (p : 0<v.re) :
    AnalyticAt ℂ (qJostSource G f x) v ∧ AnalyticAt ℂ (qJostResponseAt G f x μ) v := by
  obtain ⟨A,B⟩:=Jost.bf_data_holomorphic G (qJost_reference_static T)
    (fun r h=>Complex.ofReal_ne_zero.mpr (T.nodeless r h)) (qJost_reference_unit_clock T)
    (qJost_reference_BF T) (Complex.ofReal_ne_zero.mpr T.source) 1 p
  exact ⟨A,B.fun_add (analyticAt_const.fun_mul A)⟩

theorem qJost_physical_BF_trace (G : Jost.Background R k U0 (fun r=>D r*F r) U τ)
    (T : QBFStabilityReference R 1 D F U f x) {μ : ℝ} (m : 0<μ) {z : ℂ} (p : 0≤z.re) :
    let ψ:=Jost.outgoingField G 1 z
    let α:=qJostSource G f x z; let β:=qJostResponseAt G f x μ z
    QBFScalarTraceAt μ (qJostX ψ) (qJostTraceX α β) ∧
    QBFScalarTraceAt μ (qJostY ψ) (qJostTraceY α β) := by
  have A:=Jost.bf_data_trace G (qJost_reference_static T)
    (fun r h=>Complex.ofReal_ne_zero.mpr (T.nodeless r h)) (qJost_reference_unit_clock T)
    (qJost_reference_BF T) (Complex.ofReal_ne_zero.mpr T.source) 1 z p
  have d:=((Jost.selected_spec G 1 p).2.static G).field
  obtain ⟨X,Y⟩:=qJost_physical_BF_scheme m A d
  simpa [qJostResponseAt,qJostSource,qJostResponse,qJostTraceX,qJostTraceY,QBFTrace.shift,
    Complex.mul_re,Complex.mul_im] using And.intro X Y

#print axioms qJost_physical_BF_analytic
#print axioms qJost_physical_BF_trace
end AdS4CFT3.Scalar.Thermal
