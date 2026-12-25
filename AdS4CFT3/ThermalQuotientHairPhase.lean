import AdS4CFT3.ThermalQuotientHairOnShell
import AdS4CFT3.ThermalQuotientHairDetuning

/-! An actual local comparison at a *prescribed* Robin coupling, not
just a parametrically matched curve. F_hairy−F_bald has the quadratic
near-critical asymptotic −(κ_c−κ)²/(4 C_eff). -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

theorem prescribed_free_energy_law (μ:ℝ){g γ:ℝ}(G:0≤g)(Y:0<γ):
    Tendsto (fun d:ℝ=>qHairFree μ (qCritical μ-d) g γ (qHairAmplitude μ G Y d)/d^2) (𝓝[>]0) (𝓝 (-(1/(4*qCanonicalQuartic g γ)))):=by
  let C:=qCanonicalQuartic g γ;let a:=qHairAmplitude μ G Y;let s:=qCondensateS μ G Y;have P:0<C:=qCanonicalQuartic_pos G Y
  have L:=(exact_on_shell_free_energy μ g Y).comp ((qHairAmplitude_limit μ G Y).mono_right (nhdsGT_le_nhdsNE 0))
  have S:=((qCondensate_ratio μ G Y).mono_left (nhdsGT_le_nhdsNE 0)).pow 2
  have Q:(-(C)/4)*(C⁻¹)^2= -(1/(4*C)):=by field_simp[P.ne'] <;> ring
  rw[←Q];apply (L.mul S).congr'
  filter_upwards[exact_prescribed_robin μ G Y,qHairAmplitude_square μ G Y,(qHairAmplitude_limit μ G Y).eventually self_mem_nhdsWithin,self_mem_nhdsWithin] with d D J A N
  have X:a d≠0:=(show 0<a d from A).ne';have F:d≠0:=(show 0<d from N).ne'
  change (qHairFree μ (qHairRobinS μ g γ ((a d)^2)) g γ (a d)/(a d)^4)*(s d/d)^2=_;rw[show qHairRobinS _ _ _ ((a d)^2)=_ from D,←show (a d)^2=s d from J];field_simp[X,F] <;> ring
theorem prescribed_hairy_saddles {μ g γ:ℝ}(M:0<μ)(G:0≤g)(Y:0<γ):∀ᶠ d:ℝ in 𝓝[>]0,
    let a:=qHairAmplitude μ G Y d;let R:=qHairR g γ a;let v:=qHairSolution g γ a;let t:=qShapeShift R
    0<a ∧ 0<R ∧ qHairFree μ (qCritical μ-d) g γ a<0 ∧
    Tendsto (fun u:ℝ=>v u/u^(3/4:ℝ)+a*Real.log (μ*sqrt u/R)) (𝓝[>]0) (𝓝 (a*(qCritical μ-d))) ∧
    Tendsto (qConeReading g γ R v) (𝓝[<](1:ℝ)) (𝓝 2) ∧
    ∀u∈Ioo (0:ℝ) 1,0<qBlack (R/sqrt u) (qVacMass R+R^3*qAreaMass g γ t v u) ∧
      qAreaKG g t (qAreaMass g γ t v) (qSolvedLapse γ v) v u=0:=by
  let a:=qHairAmplitude μ G Y;have L:=qHairAmplitude_limit μ G Y
  have N:=L.mono_right (nhdsGT_le_nhdsNE 0);have U:=L.mono_right nhdsWithin_le_nhds
  filter_upwards[exact_prescribed_robin μ G Y,L.eventually self_mem_nhdsWithin,N.eventually (lower_free_energy_actual_hair G Y μ),U.eventually (exact_boundary_robin M g γ),U.eventually (hair_cone_exact g γ),U.eventually (globally_regular_hair_exterior g γ),U.eventually (finite_amplitude_Einstein_KG g γ)] with d D P F B C E K
  rw[D] at F B;refine ⟨P,C.1,F,B,C.2.2,?_⟩
  intro u X;refine ⟨E u X,?_⟩;rw[C.2.1];exact (K u X).2.2
#print axioms prescribed_hairy_saddles
#print axioms prescribed_free_energy_law
end
end AdS4CFT3.Scalar.Thermal
