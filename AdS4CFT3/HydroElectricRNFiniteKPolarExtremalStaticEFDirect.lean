import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticEFMaxwell
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEFDirect
/-!
# Actual full static extremal longitudinal covariant EF exterior

The local polar higher jets and the genuine EF readout
supply all actual metric and gauge derivatives on the
open exterior. The seven independent directly contracted
Einstein rows and all Maxwell density divergences then
vanish by the local invariant residuals. The same signed
reflection and symmetry close all sixteen covariant
Einstein rows. No ordinary tip C² is imposed on these
static decaying outer branches.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat

lemma static_ef_jet_first_eq (F:ExtremePhysicalFamily) {ψ ψd v vd:ℝ→ℂ}
    (L:StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd)
    {D DD:ℝ→EFComponents} (C:ActualEFComponentJets (extremeEFInput F 0 ψ ψd v vd) D DD)
    {u:ℝ} (U:u∈Ioo 0 1):
    D u=extremeEFReadoutD F 0 ψ ψd v vd u:=by
  have J:=static_ef_metric_jets F L U
  have B:=static_ef_point_jets F L U
  apply efComponents_ext
  · exact (C.metricD u U 0 0).unique (efReadoutD_metric_actual J 0 0)
  · exact (C.metricD u U 0 1).unique (efReadoutD_metric_actual J 0 1)
  · exact (C.metricD u U 1 1).unique (efReadoutD_metric_actual J 1 1)
  · exact (C.metricD u U 0 2).unique (efReadoutD_metric_actual J 0 2)
  · exact (C.gaugeD u U 0).unique (efGaugeV_deriv B)
  · exact (C.gaugeD u U 1).unique (efGaugeU_deriv B)

lemma static_ef_second_values (F:ExtremePhysicalFamily) {ψ ψd v vd:ℝ→ℂ}
    (L:StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    let E:=staticEFExteriorReadout F ψ ψd v vd
    let A:=extremeEFInput F 0 ψ ψd v vd
    let p:=extremePhiThird F 0 ψ ψd v vd u
    let v2:=extremeVdd F 0 ψ ψd v vd u
    let v3:=extremeVThird F 0 ψ ψd v vd u
    (E.second u).vv=efVVDD (A.b u) A.k (A.j u) p v2 v3∧
      (E.second u).vz=efVZDD (A.b u) A.k (A.j u) p v2:=by
  let E:=staticEFExteriorReadout F ψ ψd v vd
  have V:=static_ef_exterior_valid F L U
  exact ⟨(EFSecondReadoutJets.VV_eval E.J u V.core.H0 V.core.K0 V.core.q0).2.2,
    (EFSecondReadoutJets.VZ_eval E.J u V.core.H0 V.core.K0).2.2⟩

theorem static_ef_direct_independent (F:ExtremePhysicalFamily) {ψ ψd v vd:ℝ→ℂ}
    (L:StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd):
    ExtremeEFDirectIndependent F 0 ψ ψd v vd:=by
  let A:=extremeEFInput F 0 ψ ψd v vd
  let E:=staticEFExteriorReadout F ψ ψd v vd
  have C:=EFExteriorReadoutJets.exterior_component_jets E (fun u U=>static_ef_exterior_valid F L U)
  refine ⟨static_ef_maxwell_on F L,E.slope,E.second,C,?_⟩
  intro u U
  let b:=A.b u
  let J:=A.j u
  let p:=extremePhiThird F 0 ψ ψd v vd u
  let v2:=extremeVdd F 0 ψ ψd v vd u
  let v3:=extremeVThird F 0 ψ ψd v vd u
  have X:(b.x:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have N:=static_ef_point_jets F L U
  have K:A.k^2= -b.K:=by
    have k0:(A.b u).K=(F.K:ℂ):=extreme_ef_k F 0 ψ ψd v vd
    rw [k0];exact F.k_sq
  have B:=extreme_RN_blackening F 0 ψ ψd v vd U
  have fr:efFrequency b A.k=0:=extreme_ef_s F 0 ψ ψd v vd
  obtain ⟨P,V⟩:=static_ef_residuals F L U
  obtain ⟨PD,VD⟩:=static_ef_residuals_deriv F L U
  have E1:E.slope u=efReadoutD b A.k J p v2:=static_ef_jet_first_eq F L C U
  obtain ⟨eVV,eVZ⟩:=static_ef_second_values F L U
  have E2:efTimeLongSecond b A.k J p v2 v3 (E.second u)=E.second u:=by
    apply efComponents_ext
    · exact eVV.symm
    · rfl
    · rfl
    · exact eVZ.symm
    · rfl
    · rfl
  have E3:efLongSecond b A.k J p v2 (E.second u)=E.second u:=by
    apply efComponents_ext
    · rfl
    · rfl
    · rfl
    · exact eVZ.symm
    · rfl
    · rfl
  have T:=efEinstein_temporal_onshell b A.k J p v2 v3 (E.second u)
    N.a0 N.q0 X N.H0 K B P V PD VD
  have W:=efEinstein_spatial_onshell b A.k J p v2 (E.second u)
    N.a0 N.q0 X N.H0 K B P V
  dsimp only at T W
  rw [E2,fr,←E1] at T
  rw [E3,fr,←E1] at W
  exact ⟨T.1,T.2.1,T.2.2,W.1,W.2.1,W.2.2.1,W.2.2.2⟩

theorem actual_static_ef_direct_on (F:ExtremePhysicalFamily) {ψ ψd v vd:ℝ→ℂ}
    (L:StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd):
    ExtremeEFDirectOn F 0 ψ ψd v vd:=by
  obtain ⟨M,D,DD,C,E⟩:=static_ef_direct_independent F L
  refine ⟨M,D,DD,C,?_⟩
  intro u U i j
  obtain ⟨VV,VU,VZ,UU,UZ,ZZ,YY⟩:=E u U
  exact efEinstein_all_zero _ _ _ _ _ _ (by norm_num [extremeEFInput,EFReadoutInput.b])
    (ofReal_ne_zero.mpr U.1.ne') VV VU VZ UU UZ ZZ YY i j

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
