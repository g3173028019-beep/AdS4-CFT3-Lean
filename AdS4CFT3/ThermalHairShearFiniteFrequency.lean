import AdS4CFT3.ThermalHairShearIngoing
import AdS4CFT3.ThermalHairShearRenormalizedBoundary

/-!
# Finite-radius analyticity of the nonuniform gravitational shear transfer

The field and the electric metric source are obtained from the same
areally conjugated ingoing solution. Holomorphy of the electric field
uses the true canonical momentum of that solution, not a pointwise
frequency derivative of an unjustified radial derivative.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter
open scoped Topology

variable {R k D0 : ℝ} {D S τ : ℝ→ℝ}

abbrev seedField (G : ArealData R k D0 D S τ) (q : ℝ) (z : ℂ) :=
  Jost.staticField z τ (Jost.selected (G.conjugated q) (1/(R:ℂ)^2) z)

lemma static_rescale (G : ArealData R k D0 D S τ) (q : ℝ) (z : ℂ) :
    staticShear G q 1 z=rescale (seedField G q z) := by
  funext r; unfold staticShear seedField Jost.staticField horizonField rescale; ring

lemma field_frequency (G : ArealData R k D0 D S τ) (q : ℝ) {r : ℝ} (e : R<r) {v : ℂ} (p : 0<v.re) :
    AnalyticAt ℂ (fun z=>staticShear G q 1 z r) v := by
  simp only [static_rescale,rescale]
  exact analyticAt_const.fun_mul (Jost.static_selected_analytic (G.conjugated q) _ p e)

lemma field_closed_frequency (G : ArealData R k D0 D S τ) (q : ℝ) {r : ℝ} (e : R<r) :
    ContinuousOn (fun z=>staticShear G q 1 z r) Jost.retardedDomain := by
  simp only [static_rescale,rescale]
  exact continuousOn_const.mul (Jost.static_selected_continuous_spectrum (G.conjugated q) _ e)

lemma flux_at_frequency (G : ArealData R k D0 D S τ) (q : ℝ) {r : ℝ} (e : R<r) {z : ℂ} (v : 0≤z.re) :
    flux S (staticShear G q 1 z) r=Jost.momentum (Jost.principal S) (seedField G q z) r/(r:ℂ)^2+
      2*(S r:ℂ)/(r:ℂ)*seedField G q z r := by
  rw [static_rescale]
  exact rescale_flux (G.optical.radius.trans e).ne' (((Jost.selected_spec (G.conjugated q) _ v).2.static (G.conjugated q)).field r e)

lemma flux_frequency (G : ArealData R k D0 D S τ) (q : ℝ) {r : ℝ} (e : R<r) {v : ℂ} (p : 0<v.re) :
    AnalyticAt ℂ (fun z=>flux S (staticShear G q 1 z) r) v := by
  have f:=Jost.static_selected_analytic (G.conjugated q) (1/(R:ℂ)^2) p e
  have m:=Jost.momentum_selected_analytic (G.conjugated q) (1/(R:ℂ)^2) p e
  apply (m.div_const.fun_add (analyticAt_const.fun_mul f)).congr
  filter_upwards [Complex.continuous_re.continuousAt (x:=v) (Ioi_mem_nhds p)] with z hz
  exact (flux_at_frequency G q e (show 0<z.re from hz).le).symm

lemma flux_closed_frequency (G : ArealData R k D0 D S τ) (q : ℝ) {r : ℝ} (e : R<r) :
    ContinuousOn (fun z=>flux S (staticShear G q 1 z) r) Jost.retardedDomain := by
  have f:=Jost.static_selected_continuous_spectrum (G.conjugated q) (1/(R:ℂ)^2) e
  have m:=Jost.momentum_selected_continuous_spectrum (G.conjugated q) (1/(R:ℂ)^2) e
  exact ((m.div_const ((r:ℂ)^2)).add (continuousOn_const.mul f)).congr (fun z hz=>flux_at_frequency G q e hz)

theorem finite_transfer_frequency (G : ArealData R k D0 D S τ) (q : ℝ) {r : ℝ} (e : R<r) :
    let ψ:=staticShear G q 1
    let P:=fun z=>Jost.state (Y R S (ψ z)) (J R S (ψ z)) r
    ContinuousOn P Jost.retardedDomain ∧ ∀ z : ℂ,0<z.re → AnalyticAt ℂ P z := by
  dsimp only
  have A:=field_closed_frequency G q e
  have B:=flux_closed_frequency G q e
  refine ⟨(A.div_const (height R S r:ℂ)).prodMk ((continuousOn_const.mul B).sub A),?_⟩
  intro z p
  have a:=field_frequency G q e p; have b:=flux_frequency G q e p
  exact a.div_const.prod ((analyticAt_const.fun_mul b).fun_sub a)

#print axioms finite_transfer_frequency
end AdS4CFT3.Scalar.Thermal.Shear
