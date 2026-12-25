import AdS4CFT3.HydroElectricRNFiniteKPolarActualUVMetric
import AdS4CFT3.HydroElectricRNFiniteKPolarFGMetricReadout
import AdS4CFT3.HydroElectricRNFiniteKPolarUVConservation
/-!
# Complete physical boundary FG and Maxwell normal data

For the actual true retarded RN polar solution and arbitrary
six boundary sources, we combine the exact master traces,
the original gauge-component reconstruction, the actual UV
cubic limits and the exact local FG radial chart. This gives
the normal coefficients used in the covariant holographic
stress and current one-point dictionary, including every local
metric contact due to raising an index or changing radial chart.
-/
noncomputable section
set_option maxHeartbeats 1000000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat ComponentCompat.FG

/-- The actual original physical vector has the four covariant
metric FG cubic coefficients (not the mixed-index Schwarzschild
ones) and actual gauge first derivatives in the raw convention. -/
theorem physical_actual_fg_uv (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (G:ElectricSources) {ψ ψd v vd:ℝ→ℂ}
    (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    (B:CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M (F.normal S M G) ψ ψd v vd):
    let A:=physicalQuadInput F s ψ ψd v vd
    let z:=boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G)
    let b:=physicalUVData F s M G (F.normal S M G).tt (F.normal S M G).a_t ψ ψd v vd
    let P:=fgCovariantVariation b
    fgCubic F.a (fun x=> -(conformal F.a x:ℂ)*(lapse F.a x:ℂ)*quadMetric A z x)
      (-M.tt) (-t2 b) P.tt ∧
    fgCubic F.a (fun x=>(conformal F.a x:ℂ)*quadX A z x) M.tx (x2 b) P.tx ∧
    fgCubic F.a (fun x=>(conformal F.a x:ℂ)*(quadS A z x-quadY A z x))
      M.xx (s2 b-y2 b) P.xx ∧
    fgCubic F.a (fun x=>(conformal F.a x:ℂ)*quadY A z x) M.yy (y2 b) P.yy:=by
  let A:=physicalQuadInput F s ψ ψd v vd
  let z:=boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G)
  let b:=physicalUVData F s M G (F.normal S M G).tt (F.normal S M G).a_t ψ ψd v vd
  have O:=actual_quad_input_ok F L
  have U:=physical_quad_boundary_rows F S M G B
  have R:=physical_uv_relations F S M G B
  have Hd:A.Hd 0=3*(1+F.a):=by simp [A,physicalQuadInput,invariantDenD,c0]
  obtain ⟨S0,Y0,T0,X0,_,_⟩:=full_component_boundary O U
  change quadMetric A z 0=M.tt at T0
  change quadX A z 0=M.tx at X0
  change quadY A z 0=M.yy at Y0
  change quadS A z 0=M.xx+M.yy at S0
  obtain ⟨sTrace,yTrace,xTrace,tTrace,xxTrace⟩:=metric_actual_cubic O U Hd R
  have tt:=time_normal_fg (a:=F.a) (endLeft_Ico (quadMetricC O z)) tTrace
  have tx:=spatial_normal_fg (a:=F.a) (endLeft_Ico (quadXC O z)) xTrace
  have xx:=spatial_normal_fg (a:=F.a) (endLeft_Ico ((quadSC O z).sub (quadYC O z))) xxTrace
  have yy:=spatial_normal_fg (a:=F.a) (endLeft_Ico (quadYC O z)) yTrace
  change fgCubic F.a _ _ _ _ at tt tx xx yy
  rw [T0] at tt
  rw [X0] at tx
  rw [Y0] at yy
  change fgCubic F.a (fun x=>(conformal F.a x:ℂ)*(quadS A z x-quadY A z x))
    (quadS A z 0-quadY A z 0) (s2 b-y2 b)
    ((s3 b-y3 b)+(1+(F.a:ℂ))/3*(quadS A z 0-quadY A z 0)) at xx
  rw [S0,Y0,add_sub_cancel_right] at xx
  have e:b.xxSource=M.xx:=by change M.xx+M.yy-M.yy=M.xx;ring
  have eFG:(fgCovariantVariation b).xx=s3 b-y3 b+(1+(F.a:ℂ))/3*M.xx:=by
    unfold fgCovariantVariation
    dsimp only
    rw [e]
    rfl
  rw [←eFG] at xx
  exact ⟨tt,tx,xx,yy⟩

/-- A physical solution satisfies all four covariant holographic
one-point Ward equations, with the neutral AdS normalization of
the bulk variational dictionary kept explicit. These are not
standalone QFT Ward assumptions: the raw normal coefficients are
the actual limits of the original Einstein–Maxwell solution. -/
theorem PhysicalFamily.actual_holographic_conservation (F:PhysicalFamily) {s:ℂ}
    (S:s∈closedRight) (M:MetricSources) (G:ElectricSources) (cT cJ:ℂ)
    (N:cJ=4/3*cT):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd ∧
      CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M (F.normal S M G) ψ ψd v vd ∧
      let A:=physicalQuadInput F s ψ ψd v vd
      let z:=boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G)
      let b:=physicalUVData F s M G (F.normal S M G).tt (F.normal S M G).a_t ψ ψd v vd
      FullScaledComponentSolution (quadProfile A z) (Ioo (0:ℝ) 1) ∧
      cJ*currentDivergence b=0 ∧ cT*energyDivergence b=0 ∧
      cT*momentumDivergence b=cJ*electricForce b ∧
      cT*((mixedStressVariation b).tt+(mixedStressVariation b).xx+
        (mixedStressVariation b).yy)=0:=by
  obtain ⟨ψ,ψd,v,vd,L,B⟩:=F.actual_coupled_invariants S M G
  have O:=actual_quad_input_ok F L
  have R:=physical_uv_relations F S M G B
  have A:(physicalUVData F s M G (F.normal S M G).tt (F.normal S M G).a_t ψ ψd v vd).a=
      (physicalUVData F s M G (F.normal S M G).tt (F.normal S M G).a_t ψ ψd v vd).μ^2:=by
    simp [physicalUVData,inputUVData,physicalQuadInput,PhysicalFamily.a]
  exact ⟨ψ,ψd,v,vd,L,B,quadrature_full_original_equations O _,holographic_conservation _ R A cT cJ N⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
