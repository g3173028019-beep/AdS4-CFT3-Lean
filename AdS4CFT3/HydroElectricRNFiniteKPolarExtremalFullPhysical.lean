import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEFActualLie
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEFDirect
/-!
# Extremal full physical longitudinal Einstein-Maxwell solution

At any nonzero closed-causal frequency and finite nonzero
physical momentum, the actual extremal ingoing master pair
gives the original six-source Schwarzschild component solution,
the genuine EF representative of that same solution, full
true metric/Maxwell C² regularity through the future horizon,
and all sixteen independently evaluated covariant Einstein
and four Maxwell equations. The coordinate transformations
themselves need not be horizon regular.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat

theorem ExtremePhysicalFamily.actual_extremal_full_physical (F:ExtremePhysicalFamily) {s:ℂ}
    (S:0≤s.re) (s0:s≠0) (M:MetricSources) (G:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd ∧
      CoupledUV 3 F.K F.μ s (F.h s M) (F.z s G) M (F.normalFromPair s M G ψ v) ψ ψd v vd ∧
      UVWard 3 F.q (F.w s) M G (F.normalFromPair s M G ψ v) ∧
      let A:=extremeQuadInput F s ψ ψd v vd
      let z:=boundaryFree (originalBoundaryMetric M) (extremeBoundaryGauge F G)
      let P:=quadProfile A z
      let E:=extremeEFInput F s ψ ψd v vd
      FullScaledComponentSolution P (Ioo (0:ℝ) 1) ∧
      P.S 0=M.xx+M.yy ∧ P.Y 0=M.yy ∧ P.T 0=M.tt ∧ P.X 0=M.tx ∧
      P.t 0=(F.μ:ℂ)*G.atSource ∧ P.l 0=(F.μ:ℂ)*G.axSource ∧
      (∀i j:Fin 4,RadialC2 (fun u=>invariantMetricMatrix (E.output u) i j)) ∧
      (∀i:Fin 4,RadialC2 (fun u=>invariantMaxwellVector (E.output u) i)) ∧
      (∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,invariantMetricMatrix (E.output u) i j=
        inversePhase 3 s u*metricAfterGauge (A.b u) (P.p u) F.k i j) ∧
      (∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,invariantMaxwellVector (E.output u) i=
        inversePhase 3 s u*maxwellAfterGauge (A.b u) (P.p u) F.k i) ∧
      (∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,
        HasDerivAt (fun x=>inversePhase 3 s x*gaugeVector (A.b x) (P.p x) F.k i)
          (inversePhase 3 s u*gaugeVectorRadialD (A.b u) (P.p u) F.k i) u) ∧
      (∀u∈Ioo (0:ℝ) 1,
        HasDerivAt (fun x=>inversePhase 3 s x*maxwellGaugeScalar (A.b x) (P.p x) F.k)
          (inversePhase 3 s u*maxwellGaugeScalarD (A.b u) (P.p u) F.k) u) ∧
      ExtremeEFDirectOn F s ψ ψd v vd:=by
  obtain ⟨ψ,ψd,v,vd,L,B,W⟩:=F.actual_coupled_extremal S s0 M G
  let A:=extremeQuadInput F s ψ ψd v vd
  let z:=boundaryFree (originalBoundaryMetric M) (extremeBoundaryGauge F G)
  let P:=quadProfile A z
  have O:=extreme_quad_input_ok F L
  have R:=extreme_ef_input_c2_ok F S s0 L
  have U:=extreme_quad_boundary_rows F S s0 M G B
  obtain ⟨pS,pY,pT,pX,pt,pl⟩:=full_component_boundary O U
  have freq:P.waveS F.k=s:=extreme_ef_s F s ψ ψd v vd
  refine ⟨ψ,ψd,v,vd,L,B,W,quadrature_full_original_equations O z,pS,pY,pT,pX,pt,pl,
    invariantMetric_c2 R,invariantMaxwell_c2 R,?_,?_,?_,?_,extreme_ef_direct_on F S s0 L⟩
  · intro u X i j
    exact (extreme_EF_gauge_equivalence F S s0 L z X).1 i j
  · intro u X i
    exact (extreme_EF_gauge_equivalence F S s0 L z X).2 i
  · intro u X i
    have E:=ext_physical_gauge_vector_D (A:=P) ⟨X.1.le,X.2⟩ rfl (quadrature_actual_jet O z X) F.k i
    rw [freq] at E
    exact E
  · intro u X
    have E:=ext_physical_gauge_scalar_D (A:=P) ⟨X.1.le,X.2⟩ rfl (quadrature_actual_jet O z X) F.k
    rw [freq] at E
    exact E

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
