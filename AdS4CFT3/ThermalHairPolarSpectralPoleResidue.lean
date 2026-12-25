import AdS4CFT3.ThermalHairPolarSpectralDrivenResponse
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Pole residues of the coupled compact metric–scalar response

At a *hypothetical* simple zero of the true source determinant the
retarded two-control response has at most a simple pole. Its residue in
the full stress-and-scalar vector is calculated from the two incoming
columns. All two-row minors of the residue vanish. If a chosen readout
annihilates that vector the pole cannot be asserted in that readout;
otherwise there is no finite response limit. This neither assumes a
quasinormal frequency exists nor excludes multiple zeros.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

def SpectralMatrix.numerator (M : SpectralMatrix) (U V : ℂ→Cell) (a b z : ℂ) :=
  (a*M.j₁ z-M.m₁ z*b) • U z+(M.m₀ z*b-a*M.j₀ z) • V z

def SpectralMatrix.poleVector (M : SpectralMatrix) (U V : ℂ→Cell) (a b z' d : ℂ) :=
  d⁻¹ • M.numerator U V a b z'

theorem SpectralMatrix.genuine_Cramer (M : SpectralMatrix) (U V : ℂ→Cell) (a b z : ℂ) :
    M.tensor U V a b z=(M.det z)⁻¹ • M.numerator U V a b z := by
  funext i;dsimp [SpectralMatrix.tensor,SpectralMatrix.size,SpectralMatrix.matter,SpectralMatrix.numerator];ring

theorem simple_denominator {D : ℂ→ℂ} {z₀ d : ℂ} (j : HasDerivAt D d z₀) (q : D z₀=0) (n : d≠0) :
    Tendsto (fun z=>D z/(z-z₀)) (𝓝[≠]z₀) (𝓝 d) ∧ ∀ᶠ z in 𝓝[≠]z₀,D z≠0 := by
  have h:Tendsto (fun z=>D z/(z-z₀)) (𝓝[≠]z₀) (𝓝 d):=by
    apply j.tendsto_slope.congr'
    filter_upwards with z
    rw [slope_def_field,q,sub_zero]
  refine ⟨h,?_⟩
  filter_upwards [h.eventually_ne n] with z e;exact fun w=>e (by simp [w])

theorem SpectralMatrix.numerator_analytic {M : SpectralMatrix} {z₀ : ℂ} (H : M.IsAnalyticAt z₀)
    {U V : ℂ→Cell} (u : AnalyticAt ℂ U z₀) (v : AnalyticAt ℂ V z₀) (a b : ℂ) :
    AnalyticAt ℂ (M.numerator U V a b) z₀ :=
  (((analyticAt_const.mul H.drive₁).sub (H.metric₁.mul analyticAt_const)).smul u).add
    (((H.metric₀.mul analyticAt_const).sub (analyticAt_const.mul H.drive₀)).smul v)

theorem SpectralMatrix.simple_response_residue {M : SpectralMatrix} {z₀ d : ℂ} (H : M.IsAnalyticAt z₀)
    {U V : ℂ→Cell} (u : AnalyticAt ℂ U z₀) (v : AnalyticAt ℂ V z₀)
    (zero : M.det z₀=0) (jet : HasDerivAt M.det d z₀) (n : d≠0) (a b : ℂ) :
    Tendsto (fun z=>(z-z₀) • M.tensor U V a b z) (𝓝[≠]z₀) (𝓝 (M.poleVector U V a b z₀ d)) := by
  have D:=(simple_denominator jet zero n).1
  have N:=(SpectralMatrix.numerator_analytic H u v a b).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:={(z₀:ℂ)}ᶜ) (a:=z₀))
  apply ((D.inv₀ n).smul N).congr'
  filter_upwards with z
  rw [M.genuine_Cramer,smul_smul,inv_div,div_eq_mul_inv]

theorem SpectralMatrix.residue_minors (M : SpectralMatrix) (U V : ℂ→Cell) {z₀ : ℂ} (zero : M.det z₀=0) (d : ℂ) (i j : Fin 5) :
    M.poleVector U V 1 0 z₀ d i*M.poleVector U V 0 1 z₀ d j-
      M.poleVector U V 1 0 z₀ d j*M.poleVector U V 0 1 z₀ d i=0 := by
  unfold SpectralMatrix.det at zero
  dsimp [SpectralMatrix.poleVector,SpectralMatrix.numerator]
  linear_combination (norm:=ring) d⁻¹^2*(U z₀ i*V z₀ j-U z₀ j*V z₀ i)*zero

theorem pole_cannot_be_continuous {P : ℂ→Cell} {z₀ : ℂ} {R : Cell} (n : R≠0)
    (res : Tendsto (fun z=>(z-z₀) • P z) (𝓝[≠]z₀) (𝓝 R)) :
    ¬∃L : Cell,Tendsto P (𝓝[≠]z₀) (𝓝 L) := by
  rintro ⟨L,h⟩
  have t:Tendsto (fun z : ℂ=>z-z₀) (𝓝[≠]z₀) (𝓝 0):=by
    have e : Tendsto (fun z : ℂ=>z) (𝓝[≠]z₀) (𝓝 z₀):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using e.sub_const z₀
  exact n (tendsto_nhds_unique res (by simpa only [zero_smul] using t.smul h))

theorem SpectralMatrix.nonzero_adjugate {M : SpectralMatrix} {z₀ d : ℂ} (H : M.IsAnalyticAt z₀)
    (j : HasDerivAt M.det d z₀) (n : d≠0) :
    ¬(M.m₀ z₀=0 ∧ M.m₁ z₀=0 ∧ M.j₀ z₀=0 ∧ M.j₁ z₀=0) := by
  rintro ⟨a,b,c,e⟩
  have k:=(H.metric₀.differentiableAt.hasDerivAt.fun_mul H.drive₁.differentiableAt.hasDerivAt).fun_sub
    (H.metric₁.differentiableAt.hasDerivAt.fun_mul H.drive₀.differentiableAt.hasDerivAt)
  have t:HasDerivAt M.det 0 z₀:=by
    unfold SpectralMatrix.det
    apply k.congr_deriv
    simp [a,b,c,e]
  exact n (j.unique t)

#print axioms SpectralMatrix.simple_response_residue
#print axioms SpectralMatrix.residue_minors
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
