import AdS4CFT3.HydroElectricRNFiniteKPolarUVActualCubic
import AdS4CFT3.HydroElectricRNFiniteKPolarActualRawGaugeUV
/-!
# Actual metric normal coefficients of the physical retarded solution

Substitute the genuine energy and density traces and both
physical master source conditions into the raw component
UV data; then all four metric cubic limits and both actual
gauge first derivatives equal the raw longitudinal readout.
This solves the full normal-response problem in the original
Schwarzschild gauge conventions, with no extra normal-jet
or radial Ward hypotheses.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

def physicalUVData (F:PhysicalFamily) (s:ℂ) (M:MetricSources) (G:ElectricSources)
    (E J:ℂ) (ψ ψd v vd:ℝ→ℂ):UVData:=
  inputUVData (physicalQuadInput F s ψ ψd v vd)
    (originalBoundaryMetric M) (scaledBoundaryGauge F G) F.μ E J

lemma actual_uvdata_h (F:PhysicalFamily) (s:ℂ) (M:MetricSources) (G:ElectricSources)
    (E J:ℂ) (ψ ψd v vd:ℝ→ℂ):
    (physicalUVData F s M G E J ψ ψd v vd).h=F.h M s:=by
  unfold physicalUVData inputUVData UVData.h
    originalBoundaryMetric physicalQuadInput PhysicalFamily.h invMetric
  dsimp only
  ring

lemma actual_uvdata_z (F:PhysicalFamily) (s:ℂ) (M:MetricSources) (G:ElectricSources)
    (E J:ℂ) (ψ ψd v vd:ℝ→ℂ):
    (physicalUVData F s M G E J ψ ψd v vd).z=F.z G s:=by
  have μ0:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μpos.ne'
  unfold physicalUVData inputUVData UVData.z scaledBoundaryGauge
    physicalQuadInput PhysicalFamily.z invElectric
  dsimp only
  rw [F.ν_eq]
  field_simp [μ0] <;> ring

theorem physical_uv_relations (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (G:ElectricSources) {ψ ψd v vd:ℝ→ℂ}
    (B:CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M (F.normal S M G) ψ ψd v vd):
    UVRelations (physicalUVData F s M G (F.normal S M G).tt (F.normal S M G).a_t ψ ψd v vd):=by
  let A:=physicalQuadInput F s ψ ψd v vd
  let b:=physicalUVData F s M G (F.normal S M G).tt (F.normal S M G).a_t ψ ψd v vd
  have a0:(F.a:ℂ)≠0:=ofReal_ne_zero.mpr F.apos.ne'
  have q0:(F.q:ℂ)≠0:=ofReal_ne_zero.mpr F.q0
  have μ0:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μpos.ne'
  have K0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have phase0:phase F.a s 0=1:=by simp [phase,depth]
  have f0:f F.a 0=1:=by simp [f]
  have U:=physical_quad_boundary_rows F S M G B
  have k:b.K=(F.K:ℂ):=F.K_eq.symm
  have ν:b.ν=(F.μ:ℂ):=F.ν_eq
  refine ⟨a0,q0,μ0,?_,?_,?_,?_⟩
  · rw [k]
    change (F.K:ℂ)*(fieldSch F.a s ψ 0/(F.K:ℂ))=
      -3*(F.normal S M G).tt+3*(1+(F.a:ℂ))*M.yy
    unfold fieldSch
    rw [phase0,one_mul,B.energyReadout]
    field_simp [K0] <;> ring
  · rw [ν]
    change fieldSch F.a s v 0/(F.K:ℂ)=
      -(F.μ:ℂ)*(F.normal S M G).a_t+(F.a:ℂ)*M.yy-(F.a:ℂ)/2*M.tt
    unfold fieldSch
    rw [phase0,one_mul,B.densityReadout]
    field_simp [K0] <;> ring
  · rw [k,actual_uvdata_h]
    change slopeSch F.a s ψ ψd 0/(F.K:ℂ)+
      3*(1+(F.a:ℂ))/(F.K:ℂ)*(fieldSch F.a s ψ 0/(F.K:ℂ))+
      4/(F.K:ℂ)*(fieldSch F.a s v 0/(F.K:ℂ))= -F.h M s/2
    unfold slopeSch fieldSch
    rw [phase0,f0]
    simp only [one_mul,ofReal_one,inv_one,mul_one]
    have e:=B.metricSource
    field_simp [K0] at e ⊢
    linear_combination (norm:=ring) e
  · rw [ν,actual_uvdata_z]
    change slopeSch F.a s v vd 0/(F.K:ℂ)= -(F.μ:ℂ)*F.z G s
    unfold slopeSch
    rw [phase0,f0]
    simp only [one_mul,ofReal_one,inv_one,mul_one]
    field_simp [K0]
    linear_combination B.electricSource

lemma physical_uvdata_gauge_fields (F:PhysicalFamily) (s:ℂ) (M:MetricSources) (G:ElectricSources)
    (E J:ℂ) (ψ ψd v vd:ℝ→ℂ):
    let b:=physicalUVData F s M G E J ψ ψd v vd
    b.atSource=G.atSource ∧ b.axSource=G.axSource:=by
  have μ0:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μpos.ne'
  dsimp [physicalUVData,inputUVData,scaledBoundaryGauge,physicalQuadInput]
  rw [F.ν_eq]
  constructor <;>field_simp [μ0]

theorem physical_uvdata_metric_readout (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (G:ElectricSources) {ψ ψd v vd:ℝ→ℂ}
    (B:CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M (F.normal S M G) ψ ψd v vd):
    let b:=physicalUVData F s M G (F.normal S M G).tt (F.normal S M G).a_t ψ ψd v vd
    let P:=F.rawNormal S M G
    t3 b=P.tt ∧ y3 b=P.yy ∧ x3 b=P.tx ∧ s3 b-y3 b=P.xx:=by
  let b:=physicalUVData F s M G (F.normal S M G).tt (F.normal S M G).a_t ψ ψd v vd
  have R:=physical_uv_relations F S M G B
  have t:=uv_tt_trace b R
  have x:=uv_tx_trace b R
  have y:=uv_yy_trace b R
  have s3eq:=uv_s_trace b R
  have V:=physical_uvdata_gauge_fields F s M G (F.normal S M G).tt (F.normal S M G).a_t ψ ψd v vd
  have xeq:x3 b=(F.rawNormal S M G).tx:=by
    rw [x]
    change (F.w s)/(F.q:ℂ)*(F.normal S M G).tt-
      (1+(F.a:ℂ))*(M.tx+F.w s/(2*(F.q:ℂ))*(M.xx+M.yy))=_
    unfold PhysicalFamily.rawNormal rawWardReadout wardMomentumFlux
    dsimp only
    ring
  have yeq:y3 b=(F.rawNormal S M G).yy:=by
    rw [y]
    change (1+(F.a:ℂ))/2*M.tt-
      4*((F.a:ℂ)/(F.μ:ℂ))/(3*(F.q:ℂ))*((F.q:ℂ)*b.atSource+F.w s*b.axSource)-
      (F.normal S M G).tt+F.w s/(F.q:ℂ)*x3 b=_
    rw [V.1,V.2,xeq]
    unfold PhysicalFamily.rawNormal rawWardReadout rawTransversePressure
    rfl
  refine ⟨t,yeq,xeq,?_⟩
  rw [s3eq,yeq]
  rfl

/-- Genuine four metric x³ normal limits in the original coordinate
convention. The x² source corrections are determined independently
from the verified invariant source and regular rate equations. -/
theorem physical_actual_metric_uv (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (G:ElectricSources) {ψ ψd v vd:ℝ→ℂ}
    (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    (B:CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M (F.normal S M G) ψ ψd v vd):
    let A:=physicalQuadInput F s ψ ψd v vd
    let z:=boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G)
    let b:=physicalUVData F s M G (F.normal S M G).tt (F.normal S M G).a_t ψ ψd v vd
    let P:=F.rawNormal S M G
    cubicTrace (quadMetric A z) (t2 b) P.tt ∧
    cubicTrace (quadY A z) (y2 b) P.yy ∧
    cubicTrace (quadX A z) (x2 b) P.tx ∧
    cubicTrace (fun x=>quadS A z x-quadY A z x) (s2 b-y2 b) P.xx:=by
  have O:=actual_quad_input_ok F L
  have U:=physical_quad_boundary_rows F S M G B
  have R:=physical_uv_relations F S M G B
  have Hd:(physicalQuadInput F s ψ ψd v vd).Hd 0=3*(1+F.a):=by
    simp [physicalQuadInput,invariantDenD,c0]
  obtain ⟨s,y,x,t,xx⟩:=metric_actual_cubic O U Hd R
  obtain ⟨T,Y,X,XX⟩:=physical_uvdata_metric_readout F S M G B
  dsimp only
  rw [←T,←Y,←X,←XX]
  exact ⟨t,y,x,xx⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
