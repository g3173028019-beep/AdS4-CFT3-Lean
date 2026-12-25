import AdS4CFT3.ThermalHairJostPhysicalReference

/-!
# Strong complex BF data in the existing two real response quadratures

The finite response and the more delicate log-weighted derivative
condition are transported together. A boundary scheme change only
uses the already established positive-scale Robin transport.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

variable {f : ℝ→ℂ} {R x : ℝ} {a b : ℂ}

def qJostX (f : ℝ→ℂ) (x : ℝ) := (f x).re
def qJostY (f : ℝ→ℂ) (x : ℝ) := (f x).im
def qJostTraceX (a b : ℂ) : QBFTrace := ⟨a.re,b.re⟩
def qJostTraceY (a b : ℂ) : QBFTrace := ⟨a.im,b.im⟩

lemma qJostX_jet {d : ℂ} (F : HasDerivAt f d x) : HasDerivAt (qJostX f) d.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x F
lemma qJostY_jet {d : ℂ} (F : HasDerivAt f d x) : HasDerivAt (qJostY f) d.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x F

lemma qJost_bf_components (f : ℝ→ℂ) (x : ℝ) :
    (Jost.bfX f x).re=qBFScaledX (qJostX f) x ∧ (Jost.bfX f x).im=qBFScaledX (qJostY f) x := by
  simp [Jost.bfX,Jost.bfWeight,qBFScaledX,qJostX,qJostY,Complex.mul_re,Complex.mul_im]

lemma qJost_bf_slopes (F : DifferentiableAt ℝ f x) :
    (Jost.bfY f x).re=qBFScaledY (qJostX f) x ∧ (Jost.bfY f x).im=qBFScaledY (qJostY f) x := by
  obtain ⟨rx,ix⟩:=qJost_bf_components f x
  simp [Jost.bfY,Jost.bfWeight,qBFScaledY,(qJostX_jet F.hasDerivAt).deriv,(qJostY_jet F.hasDerivAt).deriv,
    ←rx,←ix,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring

theorem qJost_physical_strong_traces (H : Jost.BFTrace f a b) (diff : ∀ x,R<x → DifferentiableAt ℝ f x) :
    QBFScalarTraceAt 1 (qJostX f) (qJostTraceX a b) ∧ QBFScalarTraceAt 1 (qJostY f) (qJostTraceY a b) := by
  have cre:=Complex.continuous_re.continuousAt.tendsto.comp H.response
  have cim:=Complex.continuous_im.continuousAt.tendsto.comp H.response
  have dre:=Complex.continuous_re.continuousAt.tendsto.comp H.slope
  have dim:=Complex.continuous_im.continuousAt.tendsto.comp H.slope
  refine ⟨⟨cre.congr' ?_,?_⟩,⟨cim.congr' ?_,?_⟩⟩
  · filter_upwards with x; simp [Function.comp_def,Jost.logC,qCutScaleLog,qJostTraceX,Complex.mul_re,(qJost_bf_components f x).1]
  · rw [Complex.zero_re] at dre; apply dre.congr'
    filter_upwards [eventually_gt_atTop R] with x e
    simp [Function.comp_def,Jost.logC,qCutScaleLog,qJostTraceX,Complex.mul_re,(qJost_bf_slopes (diff x e)).1]
  · filter_upwards with x; simp [Function.comp_def,Jost.logC,qCutScaleLog,qJostTraceY,Complex.mul_im,(qJost_bf_components f x).2]
  · rw [Complex.zero_im] at dim; apply dim.congr'
    filter_upwards [eventually_gt_atTop R] with x e
    simp [Function.comp_def,Jost.logC,qCutScaleLog,qJostTraceY,Complex.mul_im,(qJost_bf_slopes (diff x e)).2]

theorem qJost_physical_BF_scheme {μ : ℝ} (m : 0<μ) (H : Jost.BFTrace f a b) (diff : ∀ x,R<x → DifferentiableAt ℝ f x) :
    QBFScalarTraceAt μ (qJostX f) ((qJostTraceX a b).shift (qBFScaleShift 1 μ)) ∧
    QBFScalarTraceAt μ (qJostY f) ((qJostTraceY a b).shift (qBFScaleShift 1 μ)) := by
  obtain ⟨X,Y⟩:=qJost_physical_strong_traces H diff
  exact ⟨X.change zero_lt_one m,Y.change zero_lt_one m⟩

#print axioms qJost_physical_BF_scheme
end AdS4CFT3.Scalar.Thermal
