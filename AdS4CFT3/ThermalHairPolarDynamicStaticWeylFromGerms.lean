import AdS4CFT3.ThermalHairPolarDynamicActualWeylHighLimit

/-!
# Nonsingular true static determinant determines the physical Robin threshold

The normalized dynamical Weyl response is the quotient
of the actual source determinants, so a genuine local
holomorphic extension with nonzero static Dirichlet
determinant identifies the finite one-sided static value.
This does not say that this value equals a thermodynamic
response before matching the unconstrained static data.
-/ 
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology
namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

theorem actual_weyl_static_value_from_true_source_germs
    {D N:ℂ→ℂ} (DA:AnalyticAt ℂ D 0) (NA:AnalyticAt ℂ N 0)
    (D0:D 0≠0)
    (dg:∀ᶠ z:ℂ in 𝓝 0,0<z.re→C.dirichletDet z=D z)
    (ng:∀ᶠ z:ℂ in 𝓝 0,0<z.re→C.scalarNumerator z=N z):
    Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[>] (0:ℝ))
      (𝓝 ((N 0/D 0).re)):=by
  let f:=fun z:ℂ=>N z/D z
  have A:AnalyticAt ℂ f 0:=NA.div DA D0
  have castLim:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)):=by
    have t:=Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))
    simpa only [ContinuousAt,Complex.ofReal_zero] using t.tendsto.mono_left nhdsWithin_le_nhds
  have L:Tendsto (fun r:ℝ=>(f (r:ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 ((N 0/D 0).re)):=
    Complex.continuous_re.continuousAt.tendsto.comp (A.continuousAt.tendsto.comp castLim)
  apply L.congr'
  filter_upwards [castLim.eventually dg,castLim.eventually ng,self_mem_nhdsWithin] with r d n rp
  have pos:0<(r:ℂ).re:=by simpa only [Complex.ofReal_re] using (show 0<r from rp)
  change (N (r:ℂ)/D (r:ℂ)).re=(C.scalarNumerator (r:ℂ)/C.dirichletDet (r:ℂ)).re
  rw [d pos,n pos]

theorem actual_robin_static_germ_threshold (B:WeylBackground P)
    (free:∀r:ℝ,0<r→C.dirichletDet (r:ℂ)≠0)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    (D N:ℂ→ℂ) (DA:AnalyticAt ℂ D 0) (NA:AnalyticAt ℂ N 0) (D0:D 0≠0)
    (dg:∀ᶠ z:ℂ in 𝓝 0,0<z.re→C.dirichletDet z=D z)
    (ng:∀ᶠ z:ℂ in 𝓝 0,0<z.re→C.scalarNumerator z=N z) (κ:ℝ):
    (∃! z:ℂ,0<z.re∧RealRobinMode P κ z)↔κ<(N 0/D 0).re:=
  C.actual_finite_hair_robin_threshold_dirichlet_free B free bgQ
    (C.actual_weyl_static_value_from_true_source_germs DA NA D0 dg ng)

end AnalyticIncomingSource
#print axioms AnalyticIncomingSource.actual_weyl_static_value_from_true_source_germs
#print axioms AnalyticIncomingSource.actual_robin_static_germ_threshold
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
