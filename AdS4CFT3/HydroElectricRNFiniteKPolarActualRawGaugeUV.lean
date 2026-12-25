import AdS4CFT3.HydroElectricRNFiniteKPolarActualGlobalComponents
import AdS4CFT3.HydroElectricRNFiniteKPolarQuadratureGaugeUV
import AdS4CFT3.HydroElectricRNFiniteKPolarRawWard
/-!
# The actual raw gauge normal coefficients of the global solution

The normalized master electric trace fixes V(0), and the
direct physical component equation fixes a_t'(0). The
spatial gauge normal coefficient follows from Maxwell Gauss.
This gives the original raw component convention at every
nonzero charge, and matches the μ-rescaled printed Ward
convention exactly.
-/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

def PhysicalFamily.rawNormal (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (A:ElectricSources):NormalCoefficients:=
  rawWardReadout F.a F.μ F.q (F.w s) M A (F.normal S M A).tt (F.normal S M A).a_t

theorem PhysicalFamily.raw_normal_ward (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (A:ElectricSources):
    RawUVWard F.a F.μ F.q (F.w s) M A (F.rawNormal S M A):=
  raw_ward_readout_spec (ofReal_ne_zero.mpr F.μpos.ne') (ofReal_ne_zero.mpr F.q0) _ _ _ _

theorem physical_actual_gauge_uv (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (G:ElectricSources) {ψ ψd v vd:ℝ→ℂ}
    (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    (B:CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M (F.normal S M G) ψ ψd v vd):
    let A:=physicalQuadInput F s ψ ψd v vd
    let z:=boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G)
    let P:=F.rawNormal S M G
    HasDerivWithinAt (fun u=>quadTimeGauge A z u/(F.μ:ℂ)) P.a_t (Ici 0) 0 ∧
    HasDerivWithinAt (fun u=>quadL A z u/(F.μ:ℂ)) P.a_x (Ici 0) 0:=by
  let A:=physicalQuadInput F s ψ ψd v vd
  let z:=boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G)
  have O:=actual_quad_input_ok F L
  have U:=physical_quad_boundary_rows F S M G B
  obtain ⟨pS,pY,pT,pX,pt,pl⟩:=full_component_boundary O U
  have M0:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μpos.ne'
  have K0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have q0:(F.q:ℂ)≠0:=ofReal_ne_zero.mpr F.q0
  have ν:(F.a:ℂ)/(F.μ:ℂ)=(F.μ:ℂ):=F.ν_eq
  have V0:A.V 0= -(F.μ:ℂ)*(F.normal S M G).a_t+(F.a:ℂ)*M.yy-(F.a:ℂ)/2*M.tt:=by
    change fieldSch F.a s v 0/(F.K:ℂ)=_
    have h:phase F.a s 0=1:=by simp [phase,depth]
    unfold fieldSch
    rw [h,one_mul,B.densityReadout]
    field_simp [K0] <;> ring
  have t0:quadTdGauge A z 0=(F.μ:ℂ)*(F.normal S M G).a_t:=by
    unfold quadTdGauge
    change -A.V 0+(F.a:ℂ)*quadY A z 0-(F.a:ℂ)/2*quadMetric A z 0=_
    change quadY A z 0=M.yy at pY
    change quadMetric A z 0=M.tt at pT
    rw [V0,pY,pT]
    ring
  have x0:quadLd A z 0/(F.μ:ℂ)=rawSpatialCurrent F.μ F.q (F.w s) M (F.normal S M G).a_t:=by
    unfold quadLd
    change quadS A z 0=M.xx+M.yy at pS
    change quadX A z 0=M.tx at pX
    change quadY A z 0=M.yy at pY
    rw [pS,pX,pY,V0]
    have f0:A.f 0=1:=U.f0
    rw [f0]
    unfold rawSpatialCurrent
    change _=(F.μ:ℂ)*(M.tx+F.w s/(2*(F.q:ℂ))*(M.xx+M.yy-M.tt))-
      F.w s/(F.q:ℂ)*(F.normal S M G).a_t
    change (F.w s*(-(F.μ:ℂ)*(F.normal S M G).a_t+(F.a:ℂ)*M.yy-(F.a:ℂ)/2*M.tt)+
        (F.a:ℂ)*F.w s*((M.xx+M.yy)/2-M.yy)+(F.a:ℂ)*(F.q:ℂ)*M.tx)/
        ((F.q:ℂ)*(1:ℂ))/(F.μ:ℂ)=_
    unfold PhysicalFamily.a
    push_cast
    field_simp [M0,q0]
    ring
  obtain ⟨t,x⟩:=quadrature_gauge_boundary_derivatives O z
  dsimp [PhysicalFamily.rawNormal,rawWardReadout]
  refine ⟨?_,?_⟩
  · apply (t.div_const (F.μ:ℂ)).congr_deriv
    rw [t0]
    field_simp [M0]
  · exact (x.div_const (F.μ:ℂ)).congr_deriv x0

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
