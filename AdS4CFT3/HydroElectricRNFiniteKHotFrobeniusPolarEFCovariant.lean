import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarEFSecond
import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinActual
/-!
# All original covariant Einstein–Maxwell rows for the true continued polar jet
Independent direct tensor contractions and existing reflection proof, not a
postulated covariance. The full row equations hold for Re s<0 as well.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

lemma continued_actual_ef_jet_first_eq (F:PhysicalFamily) {s:ℂ} 
    {ψ ψd v vd:ℝ→ℂ} (R4:PhysicalFourth F s ψ ψd v vd)
    {D DD:ℝ→EFComponents} (C:ActualEFComponentJets (physicalEFInput F s ψ ψd v vd) D DD)
    {u:ℝ} (U:u∈Ioo 0 1):
    D u=actualEFReadoutD F s ψ ψd v vd u:=by
  apply efComponents_ext
  · exact (C.metricD u U 0 0).unique (continued_physical_ef_readoutD_metric F R4 U 0 0)
  · exact (C.metricD u U 0 1).unique (continued_physical_ef_readoutD_metric F R4 U 0 1)
  · exact (C.metricD u U 1 1).unique (continued_physical_ef_readoutD_metric F R4 U 1 1)
  · exact (C.metricD u U 0 2).unique (continued_physical_ef_readoutD_metric F R4 U 0 2)
  · exact (C.gaugeD u U 0).unique (continued_physical_ef_readoutD_gauge F R4 U 0)
  · exact (C.gaugeD u U 1).unique (continued_physical_ef_readoutD_gauge F R4 U 1)

lemma continued_actual_ef_jet_second_eq (F:PhysicalFamily) {s:ℂ} 
    {ψ ψd v vd:ℝ→ℂ} (R4:PhysicalFourth F s ψ ψd v vd)
    {D DD:ℝ→EFComponents} (C:ActualEFComponentJets (physicalEFInput F s ψ ψd v vd) D DD)
    {u:ℝ} (U:u∈Ioo 0 1):
    let A:=physicalEFInput F s ψ ψd v vd
    let p:=physicalPhiThird F s ψ ψd v vd u
    let v2:=physicalVdd F s ψ ψd v vd u
    let v3:=physicalVThird F s ψ ψd v vd u
    (DD u).vv=efVVDD (A.b u) A.k (A.j u) p v2 v3∧
    (DD u).vz=efVZDD (A.b u) A.k (A.j u) p v2:=by
  have d:∀{x:ℝ},x∈Ioo (0:ℝ) 1→D x=actualEFReadoutD F s ψ ψd v vd x:=
    fun X=>continued_actual_ef_jet_first_eq F R4 C X
  have B:HasDerivAt (fun x=>(D x).vv) (DD u).vv u:=C.metricDD u U 0 0
  have Z:HasDerivAt (fun x=>(D x).vz) (DD u).vz u:=C.metricDD u U 0 2
  have P:=continued_physical_ef_vv_second_actual F R4 U
  have V:=continued_physical_ef_vz_second_actual F R4 U
  refine ⟨B.unique (P.congr_of_eventuallyEq ?_), Z.unique (V.congr_of_eventuallyEq ?_)⟩
  · filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    rw [d X]
  · filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    rw [d X]

theorem continued_actual_ef_direct_independent (F:PhysicalFamily) {s:ℂ} 
    {ψ ψd v vd:ℝ→ℂ}
    (R4:PhysicalFourth F s ψ ψd v vd):
    ActualEFDirectIndependent F s ψ ψd v vd:=by
  let A:=physicalEFInput F s ψ ψd v vd
  have R:=continued_physical_ef_input_c2_ok F R4
  obtain ⟨D,DD,C⟩:=actual_ef_component_jet_pack R
  refine ⟨continued_actual_ef_maxwell_on F R4,D,DD,C,?_⟩
  intro u U
  let b:=A.b u
  let J:=A.j u
  let p:=physicalPhiThird F s ψ ψd v vd u
  let v2:=physicalVdd F s ψ ψd v vd u
  let v3:=physicalVThird F s ψ ψd v vd u
  have X:(b.x:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have N:=continued_physical_ef_point_jets F R4 U
  have K:A.k^2= -b.K:=physical_ef_wave_square F s ψ ψd v vd u
  have B:=physical_RN_blackening F s ψ ψd v vd U
  have fr:efFrequency b A.k=s:=physical_ef_s F s ψ ψd v vd
  obtain ⟨P,V⟩:=continued_physical_ef_residuals F R4 U
  obtain ⟨PD,VD⟩:=continued_physical_ef_residuals_deriv F R4 U
  have E1:D u=efReadoutD b A.k J p v2:=continued_actual_ef_jet_first_eq F R4 C U
  obtain ⟨eVV,eVZ⟩:=continued_actual_ef_jet_second_eq F R4 C U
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


theorem continued_actual_ef_direct_on (F:PhysicalFamily) {s:ℂ} 
    {ψ ψd v vd:ℝ→ℂ}
    (R4:PhysicalFourth F s ψ ψd v vd):
    ActualEFDirectOn F s ψ ψd v vd:=by
  obtain ⟨M,D,DD,C,E⟩:=continued_actual_ef_direct_independent F R4
  refine ⟨M,D,DD,C,?_⟩
  intro u U i j
  obtain ⟨VV,VU,VZ,UU,UZ,ZZ,YY⟩:=E u U
  exact efEinstein_all_zero _ _ _ _ _ _ (ofReal_ne_zero.mpr F.apos.ne')
    (ofReal_ne_zero.mpr U.1.ne') VV VU VZ UU UZ ZZ YY i j


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
