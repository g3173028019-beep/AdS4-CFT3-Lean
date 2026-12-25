import AdS4CFT3.HydroElectricRNFiniteKPolarEFPhysicalRegular
import AdS4CFT3.HydroElectricRNFiniteKPolarEFReadoutC2
import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantFourthRegular
/-!
# Full physical EF metric/Maxwell radial C² regularity

The actual causal polar master fields now possess continuous fourth
radial derivatives through the nonextremal horizon. The regular
EF component readout depends only on second invariant derivatives
and smooth background coefficients. Hence all metric and Maxwell
components in the genuine gauge-equivalent physical representative
have two true radial derivatives with continuous horizon extensions,
including both actual one-sided derivatives at u=1.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

lemma physical_f_c2 (a:ℝ):RadialC2 (fun u:ℝ=>(f a u:ℂ)):=by
  have x:=RadialC2.clock
  have q:RadialC2 (fun u:ℝ=>1-(1+(a:ℂ))*(u:ℂ)^3+(a:ℂ)*(u:ℂ)^4):=
    ((RadialC2.const 1).sub ((x.pow 3).const_mul (1+(a:ℂ)))).add
      ((x.pow 4).const_mul (a:ℂ))
  have e:(fun u:ℝ=>(f a u:ℂ))=(fun u:ℝ=>1-(1+(a:ℂ))*(u:ℂ)^3+(a:ℂ)*(u:ℂ)^4):=by
    funext u
    unfold f
    push_cast
    ring
  rw [e]
  exact q

lemma invariantDen_c2 (a K:ℝ):RadialC2 (fun u:ℝ=>(invariantDen a K u:ℂ)):=by
  have x:=RadialC2.clock
  have q:RadialC2 (fun u:ℝ=>(K:ℂ)+(c0 a:ℂ)*(u:ℂ)-4*(a:ℂ)*(u:ℂ)^2):=
    ((RadialC2.const (K:ℂ)).add (x.const_mul (c0 a:ℂ))).sub
      ((x.pow 2).const_mul (4*(a:ℂ)))
  have e:(fun u:ℝ=>(invariantDen a K u:ℂ))=(fun u:ℝ=>(K:ℂ)+(c0 a:ℂ)*(u:ℂ)-4*(a:ℂ)*(u:ℂ)^2):=by
    funext u
    unfold invariantDen
    push_cast
    ring
  rw [e]
  exact q

lemma physical_ef_input_c2_ok (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd):
    EFReadoutC2OK (physicalEFInput F s ψ ψd v vd):=by
  let P:=invariantPhiSecond F.a F.K s ψ ψd v vd
  let V:=invariantVSecond F.a F.K s ψ ψd v vd
  let Q:=invariantPhiThird F.a F.K s ψ ψd v vd
  let W:=invariantVThird F.a F.K s ψ ψd v vd
  let Z:=invariantPhiFourth F.a F.K s ψ ψd v vd
  have R:=invariant_fourth_regular F.apos F.hot F.Kpos S L
  have ψD:∀u∈Ioo (0:ℝ) 1,HasDerivAt ψ (ψd u) u:=by
    intro u U
    obtain ⟨_,_,D,_,_,_,_,_⟩:=L.pairEquation u U
    exact D
  have vD:∀u∈Ioo (0:ℝ) 1,HasDerivAt v (vd u) u:=by
    intro u U
    obtain ⟨_,_,_,_,D,_,_,_⟩:=L.pairEquation u U
    exact D
  have φ0:RadialC2 ψ:=
    ⟨ψd,P,L.psiC.mono Ioc_subset_Icc_self,L.psiSlopeC.mono Ioc_subset_Icc_self,
      R.second.phiSecondC.mono Ioc_subset_Icc_self,ψD,R.second.phiSecondD⟩
  have φ1:RadialC2 ψd:=
    ⟨P,Q,L.psiSlopeC.mono Ioc_subset_Icc_self,R.second.phiSecondC.mono Ioc_subset_Icc_self,
      R.phiThirdC.mono Ioc_subset_Icc_self,R.second.phiSecondD,R.phiThirdD⟩
  have φ2:RadialC2 P:=
    ⟨Q,Z,R.second.phiSecondC.mono Ioc_subset_Icc_self,R.phiThirdC.mono Ioc_subset_Icc_self,
      R.phiFourthC.mono Ioc_subset_Icc_self,R.phiThirdD,R.phiFourthD⟩
  have v0:RadialC2 v:=
    ⟨vd,V,L.vC.mono Ioc_subset_Icc_self,L.vSlopeC.mono Ioc_subset_Icc_self,
      R.second.vSecondC.mono Ioc_subset_Icc_self,vD,R.second.vSecondD⟩
  have v1:RadialC2 vd:=
    ⟨V,W,L.vSlopeC.mono Ioc_subset_Icc_self,R.second.vSecondC.mono Ioc_subset_Icc_self,
      R.vThirdC.mono Ioc_subset_Icc_self,R.second.vSecondD,R.vThirdD⟩
  refine ⟨ofReal_ne_zero.mpr F.apos.ne',ofReal_ne_zero.mpr F.q0,?_,
    physical_f_c2 F.a,invariantDen_c2 F.a F.K,φ0.div_const _,φ1.div_const _,φ2.div_const _,
    v0.div_const _,v1.div_const _⟩
  intro u U
  exact ofReal_ne_zero.mpr (invariant_den_positive F.apos.le F.hot F.Kpos ⟨U.1.le,U.2⟩).ne'

lemma invariantMetric_c2 {A:EFReadoutInput} (R:EFReadoutC2OK A) (i j:Fin 4):
    RadialC2 (fun u=>invariantMetricMatrix (A.output u) i j):=by
  obtain ⟨vv,vu,uu,vz,_,_⟩:=all_ef_c2 R
  by_cases h:i=0∧j=0
  · simpa only [invariantMetricMatrix,if_pos h] using vv
  by_cases h1:(i=0∧j=1)∨(i=1∧j=0)
  · simpa only [invariantMetricMatrix,if_neg h,if_pos h1] using vu
  by_cases h2:i=1∧j=1
  · simpa only [invariantMetricMatrix,if_neg h,if_neg h1,if_pos h2] using uu
  by_cases h3:(i=0∧j=2)∨(i=2∧j=0)
  · simpa only [invariantMetricMatrix,if_neg h,if_neg h1,if_neg h2,if_pos h3] using vz
  · simpa only [invariantMetricMatrix,if_neg h,if_neg h1,if_neg h2,if_neg h3] using
      (RadialC2.const 0)

lemma invariantMaxwell_c2 {A:EFReadoutInput} (R:EFReadoutC2OK A) (i:Fin 4):
    RadialC2 (fun u=>invariantMaxwellVector (A.output u) i):=by
  obtain ⟨_,_,_,_,v,u⟩:=all_ef_c2 R
  by_cases h:i=0
  · simpa only [invariantMaxwellVector,if_pos h] using v
  by_cases h1:i=1
  · simpa only [invariantMaxwellVector,if_neg h,if_pos h1] using u
  · simpa only [invariantMaxwellVector,if_neg h,if_neg h1] using (RadialC2.const 0)

/-- Strong regularity of the actual physical covariant EF tensor:
each u²-scaled metric component and scaled Maxwell one-form
component has genuine first and second radial derivatives
continuous through the physical future horizon. In particular,
the horizon values are genuine one-sided derivatives. -/
theorem PhysicalFamily.actual_EF_C2 (F:PhysicalFamily) {s:ℂ}
    (S:s∈closedRight) (M:MetricSources) (G:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd ∧
      CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M (F.normal S M G) ψ ψd v vd ∧
      let A:=physicalQuadInput F s ψ ψd v vd
      let z:=boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G)
      let P:=quadProfile A z
      let E:=physicalEFInput F s ψ ψd v vd
      FullScaledComponentSolution P (Ioo (0:ℝ) 1) ∧
      (∀i j:Fin 4,RadialC2 (fun u=>invariantMetricMatrix (E.output u) i j)) ∧
      (∀i:Fin 4,RadialC2 (fun u=>invariantMaxwellVector (E.output u) i)) ∧
      (∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,invariantMetricMatrix (E.output u) i j=
        inversePhase F.a s u*metricAfterGauge (A.b u) (P.p u) F.spatialWave i j) ∧
      (∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,invariantMaxwellVector (E.output u) i=
        inversePhase F.a s u*maxwellAfterGauge (A.b u) (P.p u) F.spatialWave i):=by
  obtain ⟨ψ,ψd,v,vd,L,B,F0,_,_,metric,em,_,_⟩:=F.actual_regular_EF_components S M G
  have O:=physical_ef_input_c2_ok F S L
  exact ⟨ψ,ψd,v,vd,L,B,F0,invariantMetric_c2 O,invariantMaxwell_c2 O,metric,em⟩

/-- The unscaled metric tensor has the same genuine regularity
near the future horizon, since u^{-2} is smooth and nonzero
there (no conformal boundary point u=0 is asserted). -/
theorem unscaled_metric_c2 {A:EFReadoutInput} (R:EFReadoutC2OK A) (i j:Fin 4):
    RadialC2 (fun u=>invariantMetricMatrix (A.output u) i j/(u:ℂ)^2):=
  (invariantMetric_c2 R i j).div (RadialC2.clock.pow 2)
    (fun u U=>pow_ne_zero 2 (ofReal_ne_zero.mpr U.1.ne'))

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
