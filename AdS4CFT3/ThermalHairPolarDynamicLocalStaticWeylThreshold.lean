import AdS4CFT3.ThermalHairPolarDynamicLocalStaticSpectrumPhysical
import AdS4CFT3.ThermalHairPolarDynamicActualWeylHighLimit

/-!
# The actual static Weyl threshold is incoming-basis independent

A locally normalized physical canonical basis and a
global analytic incoming basis may have different
characteristic determinant values. Their response
quotients nevertheless coincide wherever Dirichlet-free:
they give the same true zero-metric, unit scalar-source
solution by physical Dirichlet uniqueness. A nonsingular
actual local static source determinant therefore gives
χ(0)=Re(N(0)/D(0)) and the exact Robin growing-mode
threshold without requiring equality of the global
determinant normalization.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex UVScale
open scoped Topology
namespace LocalCanonicalStaticPencil
variable {P:PhysicalWeylProblem} (L:LocalCanonicalStaticPencil P)

theorem actual_response_agrees_local_quotient (C:AnalyticIncomingSource P) (B:WeylBackground P):
    ∀ᶠ z:ℂ in 𝓝 0,0<z.re→DirichletFree P z→C.response z=L.N z/L.D z:=by
  filter_upwards [L.physical] with z ev zp free
  obtain ⟨S,m,a,b⟩:=ev zp
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zp;exact lt_irrefl _ zp
  have D:S.dirichletDet=L.D z:=by unfold PhysicalIncomingBasis.dirichletDet LocalCanonicalStaticPencil.D;rw [m,m,a,a]
  have N:S.scalarNumerator=L.N z:=by unfold PhysicalIncomingBasis.scalarNumerator LocalCanonicalStaticPencil.N;rw [m,m,b,b]
  have d: S.dirichletDet≠0:=(S.dirichlet_free_iff B zn).mp free
  obtain ⟨U,UP⟩:=C.response_solved zp ((C.dirichlet_free_iff B zp).mp free)
  obtain ⟨V,VP⟩:=S.unit_response_solved d
  have eq: C.response z=S.unitScalarResponse:=(dirichlet_free_weyl_unique free UP VP).1
  simpa only [PhysicalIncomingBasis.unitScalarResponse,D,N] using eq

theorem actual_finite_static_Weyl_limit (C:AnalyticIncomingSource P) (B:WeylBackground P)
    (dn:L.D 0≠0) (free:∀r:ℝ,0<r→DirichletFree P (r:ℂ)):
    Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 ((L.N 0/L.D 0).re)):=by
  let f:=fun z=>L.N z/L.D z
  have A:AnalyticAt ℂ f 0:=L.N_analytic.div L.D_analytic dn
  have castLim:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)):=by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have B0:Tendsto (fun r:ℝ=>(f (r:ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 ((L.N 0/L.D 0).re)):=
    Complex.continuous_re.continuousAt.tendsto.comp (A.continuousAt.tendsto.comp castLim)
  apply B0.congr'
  filter_upwards [castLim.eventually (L.actual_response_agrees_local_quotient C B),self_mem_nhdsWithin] with r ev rp
  have pos:0<(r:ℂ).re:=by simpa only [Complex.ofReal_re] using (show 0<r from rp)
  exact congrArg Complex.re (ev pos (free r rp)).symm

theorem actual_local_static_nonsingular_robin_threshold
    (C:AnalyticIncomingSource P) (B:WeylBackground P)
    (dn:L.D 0≠0) (free:∀r:ℝ,0<r→DirichletFree P (r:ℂ))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    (κ:ℝ):
    (∃!z:ℂ,0<z.re∧RealRobinMode P κ z)↔κ<(L.N 0/L.D 0).re:=
  C.actual_finite_hair_robin_threshold_dirichlet_free B
    (fun r rp=>(C.dirichlet_free_iff B rp).mp (free r rp)) bgQ
    (L.actual_finite_static_Weyl_limit C B dn free)

end LocalCanonicalStaticPencil
#print axioms LocalCanonicalStaticPencil.actual_local_static_nonsingular_robin_threshold
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
