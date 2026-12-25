import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarEFMaxwell
import AdS4CFT3.HydroElectricRNFiniteKPolarEFPhysicalJetsDirect
/-!
# Genuine differentiated invariant residuals on the damped branch
Actual fourth derivatives fix every first metric/gauge derivative and both
differentiated residuals in the EF Einstein contraction.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

lemma continued_physical_ef_metric_jets (F:PhysicalFamily) {s:ℂ} 
    {ψ ψd v vd:ℝ→ℂ} (R4:PhysicalFourth F s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    EFMetricPointJets (physicalEFInput F s ψ ψd v vd) u
      (physicalPhiThird F s ψ ψd v vd u) (physicalVdd F s ψ ψd v vd u):=by
  have J:=continued_physical_ef_point_jets F R4 U
  have R:=R4
  have L:=R4.second.pair
  exact ⟨J,ef_input_fp_derivative J U.1.ne',(R.phiThirdD u U).div_const _⟩

lemma continued_physical_ef_residuals_deriv (F:PhysicalFamily) {s:ℂ} 
    {ψ ψd v vd:ℝ→ℂ} (R4:PhysicalFourth F s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    let A:=physicalEFInput F s ψ ψd v vd
    efPResidualD (A.b u) A.k (A.j u) (physicalPhiThird F s ψ ψd v vd u)=0∧
    efVResidualD (A.b u) A.k (A.j u) (physicalVdd F s ψ ψd v vd u)
      (physicalVThird F s ψ ψd v vd u)=0:=by
  let A:=physicalEFInput F s ψ ψd v vd
  have J:=continued_physical_ef_metric_jets F R4 U
  have R:=R4
  have L:=R4.second.pair
  have VD:HasDerivAt (physicalVdd F s ψ ψd v vd) (physicalVThird F s ψ ψd v vd u) u:=
    (R.vThirdD u U).div_const _
  have P:=efPResidual_deriv J
  have V:=efVResidual_deriv J VD
  have P0:HasDerivAt (fun x=>efPResidual (A.b x) A.k (A.j x)) 0 u:=by
    apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (continued_physical_ef_residuals F R4 X).1
  have V0:HasDerivAt (fun x=>efVResidual (A.b x) A.k (A.j x) (physicalVdd F s ψ ψd v vd x)) 0 u:=by
    apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (continued_physical_ef_residuals F R4 X).2
  exact ⟨P.unique P0,V.unique V0⟩

lemma continued_physical_ef_readoutD_metric (F:PhysicalFamily) {s:ℂ} 
    {ψ ψd v vd:ℝ→ℂ} (R4:PhysicalFourth F s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1) (i j:Fin 4):
    HasDerivAt (fun x=>invariantMetricMatrix ((physicalEFInput F s ψ ψd v vd).output x) i j)
      (invariantMetricMatrix (actualEFReadoutD F s ψ ψd v vd u) i j) u:=
  efReadoutD_metric_actual (continued_physical_ef_metric_jets F R4 U) i j

lemma continued_physical_ef_readoutD_gauge (F:PhysicalFamily) {s:ℂ} 
    {ψ ψd v vd:ℝ→ℂ} (R4:PhysicalFourth F s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1) (i:Fin 4):
    HasDerivAt (fun x=>invariantMaxwellVector ((physicalEFInput F s ψ ψd v vd).output x) i)
      (invariantMaxwellVector (actualEFReadoutD F s ψ ψd v vd u) i) u:=by
  have J:=continued_physical_ef_point_jets F R4 U
  fin_cases i
  · exact efGaugeV_deriv J
  · exact efGaugeU_deriv J
  · exact hasDerivAt_const u 0
  · exact hasDerivAt_const u 0


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
