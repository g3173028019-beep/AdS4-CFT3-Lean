import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalInvariantFourth
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEFBackground
import AdS4CFT3.HydroElectricRNFiniteKPolarEFPhysicalC2
/-!
# True extremal metric and Maxwell radial readout

The physical denominator is K+12u(1−u), strictly positive
throughout the closed exterior even at zero temperature. The
same RN metric/Maxwell algebraic readout of the true invariants
is C² at the future extremal horizon when s is nonzero.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat

lemma extreme_ef_input_c2_ok (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd):
    EFReadoutC2OK (extremeEFInput F s ψ ψd v vd):=by
  let P:=invariantPhiSecond 3 F.K s ψ ψd v vd
  let V:=invariantVSecond 3 F.K s ψ ψd v vd
  let Q:=invariantPhiThird 3 F.K s ψ ψd v vd
  let W:=invariantVThird 3 F.K s ψ ψd v vd
  let Z:=invariantPhiFourth 3 F.K s ψ ψd v vd
  have R:=extremal_invariant_fourth_regular F.Kpos S s0 L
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
  refine ⟨by norm_num [extremeEFInput],ofReal_ne_zero.mpr F.q0,?_,
    physical_f_c2 3,invariantDen_c2 3 F.K,φ0.div_const _,φ1.div_const _,φ2.div_const _,
    v0.div_const _,v1.div_const _⟩
  intro u U
  exact ofReal_ne_zero.mpr (extreme_invariant_den_positive F.Kpos ⟨U.1.le,U.2⟩).ne'


/-- Actual coupled extremal source solution with every true
metric and one-form readout possessing two radial derivatives
through the future horizon. The exterior Einstein/Maxwell
residual verification is treated separately. -/
theorem ExtremePhysicalFamily.actual_extremal_EF_readout (F:ExtremePhysicalFamily) {s:ℂ}
    (S:0≤s.re) (s0:s≠0) (M:MetricSources) (G:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd ∧
      CoupledUV 3 F.K F.μ s (F.h s M) (F.z s G) M (F.normalFromPair s M G ψ v) ψ ψd v vd ∧
      UVWard 3 F.q (F.w s) M G (F.normalFromPair s M G ψ v) ∧
      let E:=extremeEFInput F s ψ ψd v vd
      (∀i j:Fin 4,RadialC2 (fun u=>invariantMetricMatrix (E.output u) i j)) ∧
      (∀i:Fin 4,RadialC2 (fun u=>invariantMaxwellVector (E.output u) i)):=by
  obtain ⟨ψ,ψd,v,vd,L,B,W⟩:=F.actual_coupled_extremal S s0 M G
  have O:=extreme_ef_input_c2_ok F S s0 L
  exact ⟨ψ,ψd,v,vd,L,B,W,invariantMetric_c2 O,invariantMaxwell_c2 O⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
