import AdS4CFT3.HydroElectricRNFiniteKPolarEFMaxwellPhysical
/-!
# Direct actual Maxwell PDE in the null EF representative

The actual regular EF displacement has a particularly simple
form in the electric invariant. Its true radial derivative
exists and the complete covariant density divergence vanishes
in each coordinate direction. This verifies the EF Maxwell
PDE independently of the original Schwarzschild component rows.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

/-- The radial row of the invariant displacement has a true
derivative even though the full density also contains V′. -/
lemma densityRadial_deriv {V Vd:ℝ→ℂ} {u:ℝ} {s k K:ℂ}
    (D:HasDerivAt V (Vd u) u) (j:Fin 4):
    HasDerivAt (fun x=>efDensityMatrix (-V x/K) (-k/K^2*Vd x)
        (k*s/K^2*V x) 1 j)
      (efDensityMatrix (-Vd u/K) 0 (k*s/K^2*Vd u) 1 j) u:=by
  fin_cases j
  · simp only [efDensityMatrix]
    first | exact (D.neg.div_const K).neg | exact D.div_const K
  · simp [efDensityMatrix]; exact hasDerivAt_const u 0
  · simp only [efDensityMatrix]
    exact D.const_mul _
  · simp [efDensityMatrix]; exact hasDerivAt_const u 0

/-- Every Fourier component of the covariant conservation law
vanishes directly by k²=-K and the true derivative of V. -/
lemma densityDivergence_zero {s k K V Vd:ℂ} (K0:K≠0) (W:k^2= -K)
    (j:Fin 4):
    let D:=efDensityMatrix (-V/K) (-k/K^2*Vd) (k*s/K^2*V)
    s*D 0 j+efDensityMatrix (-Vd/K) 0 (k*s/K^2*Vd) 1 j+k*D 2 j=0:=by
  fin_cases j <;>
    simp [efDensityMatrix] <;>
    field_simp [K0] <;>
    ring_nf <;>
    rw [W] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

structure ActualEFMaxwellOn (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):Prop where
  trueGaugeD:∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,
    let A:=physicalEFInput F s ψ ψd v vd
    HasDerivAt (fun x=>invariantMaxwellVector (A.output x) i)
      (invariantMaxwellVector (efMaxwellSlope A u (physicalVdd F s ψ ψd v vd u)) i) u
  divergence:∀u∈Ioo (0:ℝ) 1,∀j:Fin 4,∃Jd:ℂ,
    HasDerivAt (fun x=>actualEFDensity F s ψ ψd v vd x 1 j) Jd u∧
      s*actualEFDensity F s ψ ψd v vd u 0 j+
        Jd+F.spatialWave*actualEFDensity F s ψ ψd v vd u 2 j=0

theorem actual_ef_maxwell_on (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ}
    (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd):
    ActualEFMaxwellOn F s ψ ψd v vd:=by
  constructor
  · intro u U i
    exact efMaxwellSlope_actual (physical_ef_point_jets F S L U) i
  · intro u U j
    obtain ⟨_,_,_,_,D,_,_,_⟩:=L.pairEquation u U
    let Jd:=efDensityMatrix (-vd u/(F.K:ℂ)) 0
      (F.spatialWave*s/(F.K:ℂ)^2*vd u) 1 j
    refine ⟨Jd,?_,?_⟩
    · have E:(fun x=>actualEFDensity F s ψ ψd v vd x 1 j)=ᶠ[𝓝 u] fun x=>
          efDensityMatrix (-v x/(F.K:ℂ)) (-F.spatialWave/(F.K:ℂ)^2*vd x)
            (F.spatialWave*s/(F.K:ℂ)^2*v x) 1 j:=by
        filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
        exact actualEFDensity_eq F S L X 1 j
      exact (densityRadial_deriv (s:=s) (k:=F.spatialWave) (K:=(F.K:ℂ)) D j).congr_of_eventuallyEq E
    · rw [actualEFDensity_eq F S L U 0 j,actualEFDensity_eq F S L U 2 j]
      exact densityDivergence_zero (ofReal_ne_zero.mpr F.Kpos.ne') F.spatialWave_square j

/-- End-to-end physical result for arbitrary compatible UV
sources, the two actual causal physical master fields, the
complete original component system, and independent direct EF
Maxwell equations, with true radial C² regularity of the whole
gauge-equivalent EF tensor family. -/
theorem PhysicalFamily.actual_EF_Maxwell (F:PhysicalFamily) {s:ℂ}
    (S:s∈closedRight) (M:MetricSources) (G:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd∧
      CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M (F.normal S M G) ψ ψd v vd∧
      let A:=physicalQuadInput F s ψ ψd v vd
      let z:=boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G)
      let P:=quadProfile A z
      let E:=physicalEFInput F s ψ ψd v vd
      FullScaledComponentSolution P (Ioo (0:ℝ) 1)∧
      (∀i j:Fin 4,RadialC2 (fun u=>invariantMetricMatrix (E.output u) i j))∧
      (∀i:Fin 4,RadialC2 (fun u=>invariantMaxwellVector (E.output u) i))∧
      ActualEFMaxwellOn F s ψ ψd v vd:=by
  obtain ⟨ψ,ψd,v,vd,L,B,P,C,D,_,_⟩:=F.actual_EF_C2 S M G
  exact ⟨ψ,ψd,v,vd,L,B,P,C,D,actual_ef_maxwell_on F S L⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
