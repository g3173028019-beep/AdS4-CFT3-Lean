import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularDirichlet
import AdS4CFT3.ThermalHairPolarDynamicWeylSpectralBounds

/-!
# Physical compact-hyperbolic high-angle Dirichlet-freedom

The actual spectral parameter λ varies while the same
Einstein–KG radial functions are held fixed. Uniform
large-λ positivity excludes real positive growth. The
true conserved imaginary flux excludes the nonreal
half-plane, hence the complete physical Dirichlet
determinant has no growing zero in this range.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

def PhysicalWeylProblem.withAngular (P:PhysicalWeylProblem) (l:ℝ):PhysicalWeylProblem:=
  { P with lam:=l }

theorem high_angular_actual_dirichlet_free {P:PhysicalWeylProblem} (B:WeylBackground P)
    (dp:∀r>P.R,0<P.d r)
    {h:ℝ} (tip:Tendsto (fun r=>Angular.Tip.forceRatio
        (Angular.physicalBackground P.d P.s P.Z P.p P.b P.M P.g r)) (𝓝[>]P.R) (𝓝 h))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0)):
    ∃L:ℝ,0<L∧∀l>L,∀(W:WeylBackground (P.withAngular l)),∀z:ℂ,0<z.re→DirichletFree (P.withAngular l) z:=by
  obtain ⟨a,ra,ap,cut⟩:=robin_choose_cut (R:=P.R) (κ:=(0:ℝ)) B.mupos
  obtain ⟨L,Lp,V⟩:=Angular.actual_high_angular_Dirichlet_no_real_growth B.gpos
    B.exterior dp ra B.mupos cut tip B.metricInfinity B.gradientRate bgQ
  refine ⟨L,Lp,?_⟩
  intro l hl W z zp
  by_cases zi:z.im=0
  · have eq:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
    have F : DirichletFree (P.withAngular l) (z.re:ℂ) := by
      unfold DirichletFree
      intro β u S
      exact V l hl W.jets W.geom W.smooth W.exterior W.ell z.re zp u S.onShell S.incoming S.metric ⟨β,S.BF⟩
    rw [eq] at F
    exact F
  · exact W.dirichlet_free_offaxis zp zi

#print axioms high_angular_actual_dirichlet_free
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
