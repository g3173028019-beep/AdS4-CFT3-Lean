import AdS4CFT3.HydroElectricRNFiniteKPolarEFSecondReadoutEvaluation
import AdS4CFT3.HydroElectricRNFiniteKPolarEFPhysicalJetsDirect
/-!
# Actual second temporal EF metric derivatives from the physical pair

The exact second-order temporal readout jets are populated by
the genuinely differentiated physical RN invariant fields.
This connects the two second metric derivatives that occur in
the direct Einstein temporal and longitudinal equations.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

def physicalEFSecondReadout (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):EFSecondReadoutJets:=
  ⟨physicalEFInput F s ψ ψd v vd,physicalPhiThird F s ψ ψd v vd,
    physicalVdd F s ψ ψd v vd,physicalVThird F s ψ ψd v vd⟩

lemma physical_ef_second_readout_valid (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    (physicalEFSecondReadout F s ψ ψd v vd).ValidAt u:=by
  let J:=physicalEFSecondReadout F s ψ ψd v vd
  let A:=J.A
  have eA:A=physicalEFInput F s ψ ψd v vd:=rfl
  have K:=physical_ef_metric_jets F S L U
  have R:=invariant_fourth_regular F.apos F.hot F.Kpos S L
  have e:A.K=(F.K:ℂ):=physical_ef_k F s ψ ψd v vd
  have K0:A.K≠0:=e ▸ ofReal_ne_zero.mpr F.Kpos.ne'
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have fppD:HasDerivAt (fun y=>(A.b y).fpp) (backgroundFppD (A.b u)) u:=by
    have d:=(((hasDerivAt_const u A.K).fun_sub K.HD).const_mul (2:ℂ)).fun_add
      ((x.pow 2).const_mul (4*A.a))
    apply d.congr_deriv
    unfold backgroundFppD
    simp [eA,EFReadoutInput.b] <;>ring
  have HddD:HasDerivAt (fun y=>(A.b y).Hdd) 0 u:=by
    change HasDerivAt (fun _:ℝ=> -8*A.a) 0 u
    exact hasDerivAt_const u _
  exact ⟨K.H0,K0,K.q0,⟨K.fD,K.fpD⟩,⟨K.fpD,fppD⟩,⟨K.HD,K.HdD⟩,⟨K.HdD,HddD⟩,
    ⟨K.phiD,K.phidD⟩,⟨K.phidD,K.phiddD⟩,⟨K.vD,K.vdD⟩,⟨K.vdD,(R.vThirdD u U).div_const _⟩⟩

lemma physical_ef_vv_second_actual (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    let A:=physicalEFInput F s ψ ψd v vd
    HasDerivAt (fun x=>(actualEFReadoutD F s ψ ψd v vd x).vv)
      (efVVDD (A.b u) A.k (A.j u) (physicalPhiThird F s ψ ψd v vd u)
        (physicalVdd F s ψ ψd v vd u) (physicalVThird F s ψ ψd v vd u)) u:=by
  let J:=physicalEFSecondReadout F s ψ ψd v vd
  have K:=physical_ef_second_readout_valid F S L U
  have D:HasDerivAt J.VV.vel (J.VV.acc u) u:=(EFSecondReadoutJets.VV_valid K).second
  have q:=EFSecondReadoutJets.VV_eval J u K.H0 K.K0 K.q0
  rw [q.2.2] at D
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
  have O:=physical_ef_second_readout_valid F S L X
  exact (EFSecondReadoutJets.VV_eval J x O.H0 O.K0 O.q0).2.1.symm

lemma physical_ef_vz_second_actual (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    let A:=physicalEFInput F s ψ ψd v vd
    HasDerivAt (fun x=>(actualEFReadoutD F s ψ ψd v vd x).vz)
      (efVZDD (A.b u) A.k (A.j u) (physicalPhiThird F s ψ ψd v vd u)
        (physicalVdd F s ψ ψd v vd u)) u:=by
  let J:=physicalEFSecondReadout F s ψ ψd v vd
  have K:=physical_ef_second_readout_valid F S L U
  have D:HasDerivAt J.VZ.vel (J.VZ.acc u) u:=(EFSecondReadoutJets.VZ_valid K).second
  have q:=EFSecondReadoutJets.VZ_eval J u K.H0 K.K0
  rw [q.2.2] at D
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
  have O:=physical_ef_second_readout_valid F S L X
  exact (EFSecondReadoutJets.VZ_eval J x O.H0 O.K0).2.1.symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
