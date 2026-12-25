import AdS4CFT3.ThermalHairPolarDynamicActualMeromorphicWeyl

/-!
# Actual interlacing of real Robin growth exponents between visible Dirichlet roots

A Dirichlet determinant root with nonvanishing physical
scalar numerator is necessarily visible. Its two-sided
divergence, previously proved from the exact original
off-axis flux, supplies the signs needed for a genuine
Robin homogeneous solution between adjacent such roots.
The intervening real interval must be Dirichlet-free;
dark determinant roots are not silently discarded.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

theorem nonzero_numerator_forces_visible {a:ℝ} (B:WeylBackground P) (ha:0<a)
    (D:C.dirichletDet (a:ℂ)=0) (N:C.scalarNumerator (a:ℂ)≠0):
    Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[>]a) atTop ∧
      Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[<]a) atBot:=by
  rcases C.actual_visible_pole_classification B ha D with ⟨G,A,E⟩|⟨g,A,c,real,F,R,L⟩
  · exfalso
    have hd:∀ᶠ z in 𝓝[≠](a:ℂ),C.dirichletDet z≠0:=C.dirichlet_zeros_isolated B (a:ℂ) ha
    have eq:∀ᶠ z in 𝓝[≠](a:ℂ),C.scalarNumerator z=C.dirichletDet z*G z:=by
      filter_upwards [hd,E] with z hn h
      change C.scalarNumerator z/C.dirichletDet z=G z at h
      exact (div_eq_iff hn).mp h |>.trans (mul_comm _ _)
    have dc:ContinuousAt (C.dirichletDet) (a:ℂ):=(C.dirichlet_analytic _ ha).continuousAt
    have nc:ContinuousAt (C.scalarNumerator) (a:ℂ):=(C.numerator_analytic _ ha).continuousAt
    have L:=((dc.tendsto.mul A.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' (eq.mono (fun _ h=>h.symm))
    have e:=tendsto_nhds_unique (nc.tendsto.mono_left nhdsWithin_le_nhds) L
    exact N (by simpa only [D,zero_mul] using e)
  · exact ⟨R,L⟩

theorem actual_real_Robin_interlacing (B:WeylBackground P) {a b:ℝ}
    (ap:0<a) (ab:a<b)
    (Da:C.dirichletDet (a:ℂ)=0) (Db:C.dirichletDet (b:ℂ)=0)
    (Na:C.scalarNumerator (a:ℂ)≠0) (Nb:C.scalarNumerator (b:ℂ)≠0)
    (free:∀r∈Ioo a b,C.dirichletDet (r:ℂ)≠0) (κ:ℝ):
    ∃!r:ℝ,r∈Ioo a b∧RealRobinMode P κ (r:ℂ):=
  (C.actual_weyl_band B ap.le ab free).robin_unique_between_divergent_poles B
    (C.nonzero_numerator_forces_visible B ap Da Na).1
    (C.nonzero_numerator_forces_visible B (ap.trans ab) Db Nb).2

end AnalyticIncomingSource
#print axioms AnalyticIncomingSource.actual_real_Robin_interlacing
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
