import AdS4CFT3.ThermalHairSchwarzDirichletResponse
import AdS4CFT3.ThermalHairSchwarzPolarAnalyticChart

/-!
# From two genuine regular gravitational/scalar columns to the stable vacuum Green germ

Input only independent center-frequency ingoing solutions at an ordinary
matching radius. The concrete Schwarzschild–AdS coefficients supply
all spectral decay estimates, subtractions and differentiated dynamics.
Neither input column specifies its boundary data. Thus the physical
Green germ in the stable vacuum sector needs no ad hoc nonzero-source
determinant or pre-existing frequency family of on-shell waves.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
open Set Filter Complex Window
open scoped Topology

abbrev VacuumColumn (R a g γ lam : ℝ) (v : ℂ→Cell) (z : ℂ) :=
  CenterColumn R a g γ lam (fun _=>1) (f R) (drift R) (fun _=>0) (fun _=>0) (optical R) v z

theorem source_normalized_in_stable_vacuum {R a g γ lam μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (ra : R<a)
    (lp : 0<lam) (sector : 0≤4*lam+9*R^2-6) (mp : 0<μ) {z : ℂ} (zp : 0<z.re)
    {v u : ℂ→Cell} (j : AnalyticAt ℂ v z) (k : AnalyticAt ℂ u z)
    (S : VacuumColumn R a g γ lam v z) (T : VacuumColumn R a g γ lam u z)
    (sc : S.tip.size=1) (sv : S.tip.matter=0) (tc : T.tip.size=0) (tv : T.tip.matter=1) :
    let H:=exactExterior rp hot ra g
    let U:=H.seedChannels γ lam v;let V:=H.seedChannels γ lam u;let P:=fixedMatrix U V
    ∃ε : ℝ,0<ε ∧ ∀y∈Metric.ball z ε,P.det y≠0 ∧ ∀m j : ℂ,
      AnalyticAt ℂ (P.tensor (U.dirFields γ lam 0 0 μ) (V.dirFields γ lam 0 0 μ) m j) y ∧
      ∃! b : ℂ × ℂ,P.m₀ y*b.1+P.m₁ y*b.2=m ∧ P.j₀ y*b.1+P.j₁ y*b.2=j :=by
  let H:=exactExterior rp hot ra g
  obtain ⟨A,B,X⟩:=from_two_center_modes H ra (physical_density rp hot ra γ) (physical_rates R) j k S T sc sv tc tv mp
  apply fixed_response_analytic_at_growth rp hot lp sector mp zp A B _ 0 0
  have v:(fun r : ℝ=>quarticPrime g ((fun _ : ℝ=>(0:ℝ)) r))=(fun _ : ℝ=>(0:ℝ)):=by funext r;norm_num [quarticPrime]
  have t:(fun r : ℝ=>quarticHessian g ((fun _ : ℝ=>(0:ℝ)) r))=(fun _ : ℝ=> -(9/4:ℝ)):=by funext r;norm_num [quarticHessian]
  rw [v,t] at X;exact X

#print axioms source_normalized_in_stable_vacuum
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
