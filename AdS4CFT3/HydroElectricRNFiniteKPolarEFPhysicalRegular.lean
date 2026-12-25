import AdS4CFT3.HydroElectricRNFiniteKPolarEFPhysicalJets
import AdS4CFT3.HydroElectricRNFiniteKPolarEFReadoutContinuous
import AdS4CFT3.HydroElectricRNFiniteKPolarEFActualLie
/-!
# Genuine regular EF component representative of the physical RN polar solution

Starting with the actual global original Schwarzschild component
solution, transform by actual coordinate pullback and actual
linearized diffeomorphism and Maxwell gauge functions on the open
exterior. The transformed metric and Maxwell components coincide
with explicit invariant-jet formulas continuous through the
future horizon. This removes the prior gap between ingoing regular
invariants and a genuine regular component representative.

The gauge fixing may shift the boundary metric and Maxwell source
coordinates by local gauge transformations, but the original
Dirichlet source representative and holographic normal readout are
unchanged in the separately proved original component formulation.
The gauge vector itself need not extend to the horizon from the
singular Schwarzschild chart; the transformed EF components do.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

def physicalEFInput (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):EFReadoutInput:=
  ⟨F.a,F.q,F.w s,F.spatialWave,fun u=>(f F.a u:ℂ),fun u=>(invariantDen F.a F.K u:ℂ),
    fun u=>ψ u/(F.K:ℂ),fun u=>ψd u/(F.K:ℂ),
    fun u=>invariantPhiSecond F.a F.K s ψ ψd v vd u/(F.K:ℂ),
    fun u=>v u/(F.K:ℂ),fun u=>vd u/(F.K:ℂ)⟩

lemma physical_ef_input_ok (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd):
    EFReadoutOK (physicalEFInput F s ψ ψd v vd):=by
  have V:=invariant_second_regular F.apos F.hot F.Kpos S L
  have fC:Continuous (f F.a):=continuous_iff_continuousAt.mpr (fun u=>(fp_is_deriv F.a u).continuousAt)
  have HC:Continuous (invariantDen F.a F.K):=by unfold invariantDen;fun_prop
  refine ⟨ofReal_ne_zero.mpr F.apos.ne',ofReal_ne_zero.mpr F.q0,?_,
    (Complex.continuous_ofReal.comp fC).continuousOn,(Complex.continuous_ofReal.comp HC).continuousOn,
    (L.psiC.mono Ioc_subset_Icc_self).div_const _,(L.psiSlopeC.mono Ioc_subset_Icc_self).div_const _,
    (V.phiSecondC.mono Ioc_subset_Icc_self).div_const _,(L.vC.mono Ioc_subset_Icc_self).div_const _,
    (L.vSlopeC.mono Ioc_subset_Icc_self).div_const _⟩
  intro u U
  exact ofReal_ne_zero.mpr (invariant_den_positive F.apos.le F.hot F.Kpos ⟨U.1.le,U.2⟩).ne'

def invariantMetricMatrix (e:EFComponents) (i j:Fin 4):ℂ:=
  if i=0 ∧ j=0 then e.vv else
  if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then e.vu else
  if i=1 ∧ j=1 then e.uu else
  if (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) then e.vz else 0

def invariantMaxwellVector (e:EFComponents) (i:Fin 4):ℂ:=
  if i=0 then e.gaugeV else if i=1 then e.gaugeU else 0

lemma invariantMetric_continuous {A:EFReadoutInput} (R:EFReadoutOK A) (i j:Fin 4):
    ContinuousOn (fun u=>invariantMetricMatrix (A.output u) i j) (Ioc 0 1):=by
  obtain ⟨vv,vu,uu,vz,_,_⟩:=all_ef_continuous R
  by_cases h:i=0∧j=0
  · simpa only [invariantMetricMatrix,if_pos h] using vv
  by_cases h1:(i=0∧j=1)∨(i=1∧j=0)
  · simpa only [invariantMetricMatrix,if_neg h,if_pos h1] using vu
  by_cases h2:i=1∧j=1
  · simpa only [invariantMetricMatrix,if_neg h,if_neg h1,if_pos h2] using uu
  by_cases h3:(i=0∧j=2)∨(i=2∧j=0)
  · simpa only [invariantMetricMatrix,if_neg h,if_neg h1,if_neg h2,if_pos h3] using vz
  · simpa only [invariantMetricMatrix,if_neg h,if_neg h1,if_neg h2,if_neg h3] using
      (continuousOn_const : ContinuousOn (fun _ :ℝ=>(0:ℂ)) (Ioc 0 1))

lemma invariantMaxwell_continuous {A:EFReadoutInput} (R:EFReadoutOK A) (i:Fin 4):
    ContinuousOn (fun u=>invariantMaxwellVector (A.output u) i) (Ioc 0 1):=by
  obtain ⟨_,_,_,_,v,u⟩:=all_ef_continuous R
  by_cases h:i=0
  · simpa only [invariantMaxwellVector,if_pos h] using v
  by_cases h1:i=1
  · simpa only [invariantMaxwellVector,if_neg h,if_pos h1] using u
  · simpa only [invariantMaxwellVector,if_neg h,if_neg h1] using
      (continuousOn_const : ContinuousOn (fun _ :ℝ=>(0:ℂ)) (Ioc 0 1))

/-- Algebraic entire EF metric tensor equality, including symmetry,
zero off-diagonal spatial directions and all six eliminated gauge
components. -/
lemma rephased_metric_matrix_all (b:Background) (N:Nonzero b) (p:State) (k r:ℂ)
    (K:k^2= -b.K) (C:compatC b p=0) (D:compatD b p=0):
    ∀i j:Fin 4,invariantMetricMatrix (efReadout b k (rephasedInvariantJet b p k r)) i j=
      r*metricAfterGauge b p k i j:=by
  obtain ⟨vv,vu,uu,vz,_,_⟩:=ef_readout_all b N p k r K C D
  obtain ⟨yy,zz,uz⟩:=killed_spatial_components b p N k K
  have Y:metricAfterGauge b p k 3 3=0:=(metricAfterGauge_yy b p k).trans yy
  have Z:metricAfterGauge b p k 2 2=0:=(metricAfterGauge_zz b p k).trans zz
  have U:metricAfterGauge b p k 1 2=0:=(metricAfterGauge_uz b p k).trans uz
  have V:metricAfterGauge b p k 0 0=transformedVV b p k:=metricAfterGauge_vv b p k
  have X:metricAfterGauge b p k 0 1=transformedVU b p k:=metricAfterGauge_vu b p k
  have R:metricAfterGauge b p k 1 1=transformedUU b p k:=metricAfterGauge_uu b p k
  have T:metricAfterGauge b p k 0 2=transformedVZ b p k:=metricAfterGauge_vz b p k
  obtain ⟨a,b₁,c⟩:=metricAfterGauge_yCross b p k
  have X':metricAfterGauge b p k 1 0=transformedVU b p k:=
    (metricAfterGauge_symmetric b p k 1 0).trans X
  have T':metricAfterGauge b p k 2 0=transformedVZ b p k:=
    (metricAfterGauge_symmetric b p k 2 0).trans T
  have U':metricAfterGauge b p k 2 1=0:=(metricAfterGauge_symmetric b p k 2 1).trans U
  have a':metricAfterGauge b p k 3 0=0:=(metricAfterGauge_symmetric b p k 3 0).trans a
  have b':metricAfterGauge b p k 3 1=0:=(metricAfterGauge_symmetric b p k 3 1).trans b₁
  have c':metricAfterGauge b p k 3 2=0:=(metricAfterGauge_symmetric b p k 3 2).trans c
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [invariantMetricMatrix,V,X,R,T,Y,Z,U,a,b₁,c,vv,vu,uu,vz,X',T',U',a',b',c']

lemma rephased_maxwell_vector_all (b:Background) (N:Nonzero b) (p:State) (k r:ℂ)
    (K:k^2= -b.K) (C:compatC b p=0) (D:compatD b p=0):
    ∀i:Fin 4,invariantMaxwellVector (efReadout b k (rephasedInvariantJet b p k r)) i=
      r*maxwellAfterGauge b p k i:=by
  obtain ⟨_,_,_,_,v,u⟩:=ef_readout_all b N p k r K C D
  have V:=maxwellAfterGauge_v b N p k K
  have U:=maxwellAfterGauge_u b N p k K
  have Z:=maxwellAfterGauge_z b N p k K
  have Y:=maxwellAfterGauge_y b p k
  intro i
  fin_cases i <;> simp [invariantMaxwellVector,V,U,Z,Y,v,u]

/-- The transformed all-index metric and Maxwell tensors of
the original component solution coincide with the actual EF
invariant jet output everywhere in the open exterior. -/
theorem physical_EF_gauge_equivalence (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    let A:=physicalQuadInput F s ψ ψd v vd
    let P:=quadProfile A z
    let E:=(physicalEFInput F s ψ ψd v vd).output u
    (∀i j:Fin 4,invariantMetricMatrix E i j=
      inversePhase F.a s u*metricAfterGauge (A.b u) (P.p u) F.spatialWave i j) ∧
    (∀i:Fin 4,invariantMaxwellVector E i=
      inversePhase F.a s u*maxwellAfterGauge (A.b u) (P.p u) F.spatialWave i):=by
  let A:=physicalQuadInput F s ψ ψd v vd
  let P:=quadProfile A z
  have O:=actual_quad_input_ok F L
  have C:=quad_compatible O z U
  have K:=physical_ef_wave_square F s ψ ψd v vd u
  have e:=actual_ef_rephased_jet F S L z U
  have E:(physicalEFInput F s ψ ψd v vd).output u=
      efReadout (A.b u) F.spatialWave (physicalEFJet F s ψ ψd v vd u):=rfl
  dsimp only
  rw [E,←e]
  exact ⟨rephased_metric_matrix_all _ (O.nonzero U) _ _ _ K C.1 C.2,
    rephased_maxwell_vector_all _ (O.nonzero U) _ _ _ K C.1 C.2⟩

/-- Both original and transformed physical fields are true
radial curves, all gauge vector and scalar radial derivatives
are actual, and the metric/Maxwell transformed tensors extend
continuously through the future horizon in this EF gauge.
The EF gauge can shift boundary source coordinates; the original
radial gauge has the exact six Dirichlet boundary values. -/
theorem PhysicalFamily.actual_regular_EF_components (F:PhysicalFamily) {s:ℂ}
    (S:s∈closedRight) (M:MetricSources) (G:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd ∧
      CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M (F.normal S M G) ψ ψd v vd ∧
      let A:=physicalQuadInput F s ψ ψd v vd
      let z:=boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G)
      let P:=quadProfile A z
      let E:=physicalEFInput F s ψ ψd v vd
      FullScaledComponentSolution P (Ioo (0:ℝ) 1) ∧
      (∀i j:Fin 4,ContinuousOn (fun u=>invariantMetricMatrix (E.output u) i j) (Ioc 0 1)) ∧
      (∀i:Fin 4,ContinuousOn (fun u=>invariantMaxwellVector (E.output u) i) (Ioc 0 1)) ∧
      (∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,invariantMetricMatrix (E.output u) i j=
        inversePhase F.a s u*metricAfterGauge (A.b u) (P.p u) F.spatialWave i j) ∧
      (∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,invariantMaxwellVector (E.output u) i=
        inversePhase F.a s u*maxwellAfterGauge (A.b u) (P.p u) F.spatialWave i) ∧
      (∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,
        HasDerivAt (fun x=>inversePhase F.a s x*gaugeVector (A.b x) (P.p x) F.spatialWave i)
          (inversePhase F.a s u*gaugeVectorRadialD (A.b u) (P.p u) F.spatialWave i) u) ∧
      (∀u∈Ioo (0:ℝ) 1,
        HasDerivAt (fun x=>inversePhase F.a s x*maxwellGaugeScalar (A.b x) (P.p x) F.spatialWave)
          (inversePhase F.a s u*maxwellGaugeScalarD (A.b u) (P.p u) F.spatialWave) u):=by
  obtain ⟨ψ,ψd,v,vd,L,B⟩:=F.actual_coupled_invariants S M G
  let A:=physicalQuadInput F s ψ ψd v vd
  let z:=boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G)
  let P:=quadProfile A z
  have O:=actual_quad_input_ok F L
  have R:=physical_ef_input_ok F S L
  have S':P.waveS F.spatialWave=s:=physical_ef_frequency F s ψ ψd v vd 0
  refine ⟨ψ,ψd,v,vd,L,B,quadrature_full_original_equations O z,
    invariantMetric_continuous R,invariantMaxwell_continuous R,?_,?_,?_,?_⟩
  · intro u U
    exact (physical_EF_gauge_equivalence F S L z U).1
  · intro u U
    exact (physical_EF_gauge_equivalence F S L z U).2
  · intro u U i
    have H:=physical_gauge_vector_D F.apos.le F.hot ⟨U.1.le,U.2⟩ (A:=P)
      rfl (quadrature_actual_jet O z U) F.spatialWave i
    rw [S'] at H
    exact H
  · intro u U
    have H:=physical_gauge_scalar_D F.apos.le F.hot ⟨U.1.le,U.2⟩ (A:=P)
      rfl (quadrature_actual_jet O z U) F.spatialWave
    rw [S'] at H
    exact H

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
