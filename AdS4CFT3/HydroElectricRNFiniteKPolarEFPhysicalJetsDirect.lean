import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinUUPhysical
import AdS4CFT3.HydroElectricRNFiniteKPolarEFMetricSlopeActual
import AdS4CFT3.HydroElectricRNFiniteKPolarEFResidualDerivative
import AdS4CFT3.HydroElectricRNFiniteKPolarEFMaxwellPhysical
import AdS4CFT3.HydroElectricRNFiniteKPolarEFActualJetPack
/-!
# Actual physical EF jets and differentiated invariant equations

The hot charged RN family supplies every derivative required
by the direct EF Einstein residual identities. Both invariant
residuals and their true radial derivatives vanish at every
interior radius. The first derivative of the physical metric
and Maxwell components is the explicitly differentiated
regular invariant readout.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

def physicalPhiThird (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  invariantPhiThird F.a F.K s ψ ψd v vd u/(F.K:ℂ)
def physicalVThird (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  invariantVThird F.a F.K s ψ ψd v vd u/(F.K:ℂ)

lemma ef_input_fp_derivative {A:EFReadoutInput} {u:ℝ} {vdd:ℂ}
    (J:EFMaxwellPointJets A u vdd) (U:u≠0):
    HasDerivAt (fun x=>(A.b x).fp) (A.b u).fpp u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have D:=x.fun_mul ((hasDerivAt_const u A.K).fun_sub J.HD)
  apply D.congr_deriv
  unfold Background.fpp Background.Hd
  dsimp only [EFReadoutInput.b,EFReadoutInput.K,Background.K]
  field_simp [ofReal_ne_zero.mpr U]
  ring

lemma physical_ef_metric_jets (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    EFMetricPointJets (physicalEFInput F s ψ ψd v vd) u
      (physicalPhiThird F s ψ ψd v vd u) (physicalVdd F s ψ ψd v vd u):=by
  have J:=physical_ef_point_jets F S L U
  have R:=invariant_fourth_regular F.apos F.hot F.Kpos S L
  exact ⟨J,ef_input_fp_derivative J U.1.ne',(R.phiThirdD u U).div_const _⟩

lemma physical_ef_residuals_deriv (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    let A:=physicalEFInput F s ψ ψd v vd
    efPResidualD (A.b u) A.k (A.j u) (physicalPhiThird F s ψ ψd v vd u)=0∧
    efVResidualD (A.b u) A.k (A.j u) (physicalVdd F s ψ ψd v vd u)
      (physicalVThird F s ψ ψd v vd u)=0:=by
  let A:=physicalEFInput F s ψ ψd v vd
  have J:=physical_ef_metric_jets F S L U
  have R:=invariant_fourth_regular F.apos F.hot F.Kpos S L
  have VD:HasDerivAt (physicalVdd F s ψ ψd v vd) (physicalVThird F s ψ ψd v vd u) u:=
    (R.vThirdD u U).div_const _
  have P:=efPResidual_deriv J
  have V:=efVResidual_deriv J VD
  have P0:HasDerivAt (fun x=>efPResidual (A.b x) A.k (A.j x)) 0 u:=by
    apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (physical_ef_residuals F S L X).1
  have V0:HasDerivAt (fun x=>efVResidual (A.b x) A.k (A.j x) (physicalVdd F s ψ ψd v vd x)) 0 u:=by
    apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (physical_ef_residuals F S L X).2
  exact ⟨P.unique P0,V.unique V0⟩

def actualEFReadoutD (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):EFComponents:=
  let A:=physicalEFInput F s ψ ψd v vd
  efReadoutD (A.b u) A.k (A.j u) (physicalPhiThird F s ψ ψd v vd u) (physicalVdd F s ψ ψd v vd u)

lemma physical_ef_readoutD_metric (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1) (i j:Fin 4):
    HasDerivAt (fun x=>invariantMetricMatrix ((physicalEFInput F s ψ ψd v vd).output x) i j)
      (invariantMetricMatrix (actualEFReadoutD F s ψ ψd v vd u) i j) u:=
  efReadoutD_metric_actual (physical_ef_metric_jets F S L U) i j

lemma physical_ef_readoutD_gauge (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1) (i:Fin 4):
    HasDerivAt (fun x=>invariantMaxwellVector ((physicalEFInput F s ψ ψd v vd).output x) i)
      (invariantMaxwellVector (actualEFReadoutD F s ψ ψd v vd u) i) u:=by
  have J:=physical_ef_point_jets F S L U
  fin_cases i
  · exact efGaugeV_deriv J
  · exact efGaugeU_deriv J
  · exact hasDerivAt_const u 0
  · exact hasDerivAt_const u 0

lemma physical_RN_blackening (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) {u:ℝ}
    (U:u∈Ioo 0 1):RNBlackeningIdentity ((physicalEFInput F s ψ ψd v vd).b u):=by
  let A:=physicalEFInput F s ψ ψd v vd
  have E:(A.b u).fp=(fp F.a u:ℂ):=(quad_background_coeffs F s ψ ψd v vd U).1
  change (u:ℂ)*(A.b u).fp=3*((f F.a u:ℂ)-1)+(F.a:ℂ)*(u:ℂ)^4
  rw [E]
  unfold fp f
  push_cast
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
