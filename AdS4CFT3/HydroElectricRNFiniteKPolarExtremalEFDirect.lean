import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEFSecondReadout
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEFMaxwell
import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinActual
/-!
# Full covariant extremal EF Einstein–Maxwell equations

Uses the actual source-normalized same two extremal invariant
fields, actual EF readout derivatives through second order,
seven independently derived covariant Einstein rows, and the
already proved all-index parity and symmetry. The full
four-coordinate Maxwell density divergence also vanishes.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat


lemma extreme_ef_jet_first_eq (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    {D DD:ℝ→EFComponents} (C:ActualEFComponentJets (extremeEFInput F s ψ ψd v vd) D DD)
    {u:ℝ} (U:u∈Ioo 0 1):
    D u=extremeEFReadoutD F s ψ ψd v vd u:=by
  apply efComponents_ext
  · exact (C.metricD u U 0 0).unique (extreme_ef_readoutD_metric F S s0 L U 0 0)
  · exact (C.metricD u U 0 1).unique (extreme_ef_readoutD_metric F S s0 L U 0 1)
  · exact (C.metricD u U 1 1).unique (extreme_ef_readoutD_metric F S s0 L U 1 1)
  · exact (C.metricD u U 0 2).unique (extreme_ef_readoutD_metric F S s0 L U 0 2)
  · exact (C.gaugeD u U 0).unique (extreme_ef_readoutD_gauge F S s0 L U 0)
  · exact (C.gaugeD u U 1).unique (extreme_ef_readoutD_gauge F S s0 L U 1)

lemma extreme_ef_jet_second_eq (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    {D DD:ℝ→EFComponents} (C:ActualEFComponentJets (extremeEFInput F s ψ ψd v vd) D DD)
    {u:ℝ} (U:u∈Ioo 0 1):
    let A:=extremeEFInput F s ψ ψd v vd
    let p:=extremePhiThird F s ψ ψd v vd u
    let v2:=extremeVdd F s ψ ψd v vd u
    let v3:=extremeVThird F s ψ ψd v vd u
    (DD u).vv=efVVDD (A.b u) A.k (A.j u) p v2 v3∧
    (DD u).vz=efVZDD (A.b u) A.k (A.j u) p v2:=by
  have d:∀{x:ℝ},x∈Ioo (0:ℝ) 1→D x=extremeEFReadoutD F s ψ ψd v vd x:=
    fun X=>extreme_ef_jet_first_eq F S s0 L C X
  have B:HasDerivAt (fun x=>(D x).vv) (DD u).vv u:=C.metricDD u U 0 0
  have Z:HasDerivAt (fun x=>(D x).vz) (DD u).vz u:=C.metricDD u U 0 2
  have P:=extreme_ef_vv_second_actual F S s0 L U
  have V:=extreme_ef_vz_second_actual F S s0 L U
  refine ⟨B.unique (P.congr_of_eventuallyEq ?_), Z.unique (V.congr_of_eventuallyEq ?_)⟩
  · filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    rw [d X]
  · filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    rw [d X]

structure ExtremeEFDirectIndependent (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):Prop where
  maxwell:ExtremeEFMaxwellOn F s ψ ψd v vd
  einstein:∃D DD:ℝ→EFComponents,
    ActualEFComponentJets (extremeEFInput F s ψ ψd v vd) D DD∧
    ∀u∈Ioo (0:ℝ) 1,
      let A:=extremeEFInput F s ψ ψd v vd
      let r:=efEinsteinResidual (A.b u) s F.k (A.output u) (D u) (DD u)
      r 0 0=0∧r 0 1=0∧r 0 2=0∧r 1 1=0∧r 1 2=0∧r 2 2=0∧r 3 3=0

theorem extreme_ef_direct_independent (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ}
    (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd):
    ExtremeEFDirectIndependent F s ψ ψd v vd:=by
  let A:=extremeEFInput F s ψ ψd v vd
  have R:=extreme_ef_input_c2_ok F S s0 L
  obtain ⟨D,DD,C⟩:=actual_ef_component_jet_pack R
  refine ⟨extreme_ef_maxwell_on F S s0 L,D,DD,C,?_⟩
  intro u U
  let b:=A.b u
  let J:=A.j u
  let p:=extremePhiThird F s ψ ψd v vd u
  let v2:=extremeVdd F s ψ ψd v vd u
  let v3:=extremeVThird F s ψ ψd v vd u
  have X:(b.x:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have N:=extreme_ef_point_jets F S s0 L U
  have K:A.k^2= -b.K:=by
    have k0:(A.b u).K=(F.K:ℂ):=extreme_ef_k F s ψ ψd v vd
    rw [k0];exact F.k_sq
  have B:=extreme_RN_blackening F s ψ ψd v vd U
  have fr:efFrequency b A.k=s:=extreme_ef_s F s ψ ψd v vd
  obtain ⟨P,V⟩:=extreme_ef_residuals F S s0 L U
  obtain ⟨PD,VD⟩:=extreme_ef_residuals_deriv F S s0 L U
  have E1:D u=efReadoutD b A.k J p v2:=extreme_ef_jet_first_eq F S s0 L C U
  obtain ⟨eVV,eVZ⟩:=extreme_ef_jet_second_eq F S s0 L C U
  have E2:efTimeLongSecond b A.k J p v2 v3 (DD u)=DD u:=by
    apply efComponents_ext
    · exact eVV.symm
    · rfl
    · rfl
    · exact eVZ.symm
    · rfl
    · rfl
  have E3:efLongSecond b A.k J p v2 (DD u)=DD u:=by
    apply efComponents_ext
    · rfl
    · rfl
    · rfl
    · exact eVZ.symm
    · rfl
    · rfl
  have T:=efEinstein_temporal_onshell b A.k J p v2 v3 (DD u)
    N.a0 N.q0 X N.H0 K B P V PD VD
  have W:=efEinstein_spatial_onshell b A.k J p v2 (DD u)
    N.a0 N.q0 X N.H0 K B P V
  dsimp only at T W
  rw [E2,fr,←E1] at T
  rw [E3,fr,←E1] at W
  exact ⟨T.1,T.2.1,T.2.2,W.1,W.2.1,W.2.2.1,W.2.2.2⟩


structure ExtremeEFDirectOn (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):Prop where
  maxwell:ExtremeEFMaxwellOn F s ψ ψd v vd
  einstein:∃D DD:ℝ→EFComponents,
    ActualEFComponentJets (extremeEFInput F s ψ ψd v vd) D DD∧
    ∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,
      let A:=extremeEFInput F s ψ ψd v vd
      efEinsteinResidual (A.b u) s F.k (A.output u) (D u) (DD u) i j=0

theorem extreme_ef_direct_on (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ}
    (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd):
    ExtremeEFDirectOn F s ψ ψd v vd:=by
  obtain ⟨M,D,DD,C,E⟩:=extreme_ef_direct_independent F S s0 L
  refine ⟨M,D,DD,C,?_⟩
  intro u U i j
  obtain ⟨VV,VU,VZ,UU,UZ,ZZ,YY⟩:=E u U
  exact efEinstein_all_zero _ _ _ _ _ _ (by norm_num [extremeEFInput,EFReadoutInput.b])
    (ofReal_ne_zero.mpr U.1.ne') VV VU VZ UU UZ ZZ YY i j


theorem ExtremePhysicalFamily.actual_extremal_EF_FullCovariant (F:ExtremePhysicalFamily) {s:ℂ}
    (S:0≤s.re) (s0:s≠0) (M:MetricSources) (G:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd ∧
      CoupledUV 3 F.K F.μ s (F.h s M) (F.z s G) M (F.normalFromPair s M G ψ v) ψ ψd v vd ∧
      UVWard 3 F.q (F.w s) M G (F.normalFromPair s M G ψ v) ∧
      let A:=extremeEFInput F s ψ ψd v vd
      (∀i j:Fin 4,RadialC2 (fun u=>invariantMetricMatrix (A.output u) i j)) ∧
      (∀i:Fin 4,RadialC2 (fun u=>invariantMaxwellVector (A.output u) i)) ∧
      ExtremeEFDirectOn F s ψ ψd v vd:=by
  obtain ⟨ψ,ψd,v,vd,L,B,W,C,D⟩:=F.actual_extremal_EF_readout S s0 M G
  exact ⟨ψ,ψd,v,vd,L,B,W,C,D,extreme_ef_direct_on F S s0 L⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
