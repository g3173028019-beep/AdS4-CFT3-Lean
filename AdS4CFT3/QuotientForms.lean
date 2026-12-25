import AdS4CFT3.LensFluxChart
import Mathlib.Analysis.Convex.PathConnected

/-! # The descended magnetic form as canonical local data on S⁷/Zₖ
Compatible pullbacks on local plots define the form without giving the entire
lens space an artificial global coordinate chart. Every representative lifts
to the previously constructed sphere field; no selected lift contributes to
the value. The final local theorem uses precisely the supergravity field
which satisfies the differential equations on the explicit product chart.
-/
noncomputable section
namespace AdS4CFT3.QuotientForms
open Gravity LensCover LensFlux LensFluxChart Stereographic FluxForms Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A differentiable local lift at a plot point. The underlying map is only
required to be a lift on its open neighborhood. -/
structure PlotLift (k : ℕ) (plot : V → Lens k) (a : V) where
  domain : Set V
  domain_open : IsOpen domain
  contains : a ∈ domain
  up : V → SevenSphere
  continuousOn : ContinuousOn up domain
  projection_eq : domain.EqOn (projection k ∘ up) plot
  regular : DifferentiableAt ℝ (fun z => (up z).val) a

def liftMagnetic {k : ℕ} {plot : V → Lens k} {a : V} (R f : ℝ) (P : PlotLift k plot a) :
    V [⋀^Fin 7]→ₗ[ℝ] ℝ :=
  ((-f)*R^7) • (angular (P.up a)).compLinearMap (fderiv ℝ (fun z => (P.up z).val) a).toLinearMap

theorem liftMagnetic_apply {k : ℕ} {plot : V → Lens k} {a : V} (R f : ℝ)
    (P : PlotLift k plot a) (v : Fin 7 → V) :
    liftMagnetic R f P v = magneticPlot R f P.up a v := by
  simp only [liftMagnetic,magneticPlot,smul_apply,smul_eq_mul,AlternatingMap.compLinearMap_apply,
    ContinuousLinearMap.coe_coe]

/-- The domains of two lifts may differ; an actual connected metric ball
inside their overlap supplies the neighborhood where their derivatives agree. -/
theorem liftMagnetic_unique {k : ℕ} [NeZero k] {plot : V → Lens k} {a : V} (R f : ℝ)
    (P Q : PlotLift k plot a) : liftMagnetic R f P = liftMagnetic R f Q := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (P.domain_open.inter Q.domain_open) a ⟨P.contains,Q.contains⟩
  have hP : Metric.ball a r ⊆ P.domain := fun _ hx => (hs hx).1
  have hQ : Metric.ball a r ⊆ Q.domain := fun _ hx => (hs hx).2
  apply AlternatingMap.ext; intro v
  rw [liftMagnetic_apply,liftMagnetic_apply]
  exact local_magnetic_descent k R f Metric.isOpen_ball (convex_ball a r).isPreconnected
    (Q.continuousOn.mono hQ) (P.continuousOn.mono hP)
    (fun _ hx => (P.projection_eq (hP hx)).trans (Q.projection_eq (hQ hx)).symm)
    (Metric.mem_ball_self hr) Q.regular v

/-- The canonical seven-form assigned to any locally liftable lens plot. -/
def quotientMagnetic (k : ℕ) (R f : ℝ) (plot : V → Lens k) (a : V)
    (h : Nonempty (PlotLift k plot a)) : V [⋀^Fin 7]→ₗ[ℝ] ℝ :=
  liftMagnetic R f (Classical.choice h)

theorem quotientMagnetic_lift {k : ℕ} [NeZero k] {plot : V → Lens k} {a : V} (R f : ℝ)
    (h : Nonempty (PlotLift k plot a)) (P : PlotLift k plot a) :
    quotientMagnetic k R f plot a h = liftMagnetic R f P :=
  liftMagnetic_unique R f _ _

theorem unitChart_continuous : Continuous unitChart := by
  apply Continuous.subtype_mk
  exact continuous_iff_continuousAt.mpr fun y => (unitChart_diff y).continuousAt

def chartLift (k : ℕ) (y : Y) : PlotLift k (projection k ∘ unitChart) y where
  domain := Set.univ
  domain_open := isOpen_univ
  contains := Set.mem_univ _
  up := unitChart
  continuousOn := unitChart_continuous.continuousOn
  projection_eq := by intro z hz; rfl
  regular := unitChart_diff y

/-- Downstairs field on its explicit spherical chart = upstairs checked
magnetic field, exactly as signed alternating forms (not just their norms). -/
theorem quotient_chart_field (k : ℕ) [NeZero k] (R f : ℝ) (y : Y) :
    quotientMagnetic k R f (projection k ∘ unitChart) y ⟨chartLift k y⟩ =
    (sevenVolume R (-f) y).toAlternatingMap := by
  rw [quotientMagnetic_lift R f _ (chartLift k y)]
  apply AlternatingMap.ext; intro v
  rw [liftMagnetic_apply]
  exact stereographic_magnetic_plot R f y v

/-- Local classical solution together with the actual canonical quotient
internal flux factor on AdS₄×(S⁷/Zₖ); independent of a chosen lift. -/
theorem local_lens_freund_rubin (k : ℕ) [NeZero k] (L : ℝ) (x : X) (hL : 0<L) (hz : 0<x.1 0) :
    ClassicalSolution.SatisfiesClassicalEquations L x ∧
    quotientMagnetic k (2*L) (3/L) (projection k ∘ unitChart) x.2 ⟨chartLift k x.2⟩ =
      (sevenVolume (2*L) (-(3/L)) x.2).toAlternatingMap :=
  ⟨ClassicalSolution.freund_rubin_classical L x hL hz,quotient_chart_field k (2*L) (3/L) x.2⟩

end AdS4CFT3.QuotientForms
