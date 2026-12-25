import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEFReadout
import AdS4CFT3.HydroElectricRNFiniteKPolarEFSecondReadoutPhysical
/-!
# Extremal physical EF readout jet and differentiated residues

The exact generic EF metric and Maxwell differential formulas
apply to the true extremal invariant derivatives. We identify
both genuine second temporal metric derivatives, and prove
that the two actual first-order derivatives of the invariant
equation residuals also vanish.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat
def extremePhiThird (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  invariantPhiThird 3 F.K s ψ ψd v vd u/(F.K:ℂ)
def extremeVThird (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  invariantVThird 3 F.K s ψ ψd v vd u/(F.K:ℂ)

lemma extreme_ef_metric_jets (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    EFMetricPointJets (extremeEFInput F s ψ ψd v vd) u
      (extremePhiThird F s ψ ψd v vd u) (extremeVdd F s ψ ψd v vd u):=by
  have J:=extreme_ef_point_jets F S s0 L U
  have R:=extremal_invariant_fourth_regular F.Kpos S s0 L
  exact ⟨J,ef_input_fp_derivative J U.1.ne',(R.phiThirdD u U).div_const _⟩

lemma extreme_ef_residuals_deriv (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    let A:=extremeEFInput F s ψ ψd v vd
    efPResidualD (A.b u) A.k (A.j u) (extremePhiThird F s ψ ψd v vd u)=0∧
    efVResidualD (A.b u) A.k (A.j u) (extremeVdd F s ψ ψd v vd u)
      (extremeVThird F s ψ ψd v vd u)=0:=by
  let A:=extremeEFInput F s ψ ψd v vd
  have J:=extreme_ef_metric_jets F S s0 L U
  have R:=extremal_invariant_fourth_regular F.Kpos S s0 L
  have VD:HasDerivAt (extremeVdd F s ψ ψd v vd) (extremeVThird F s ψ ψd v vd u) u:=
    (R.vThirdD u U).div_const _
  have P:=efPResidual_deriv J
  have V:=efVResidual_deriv J VD
  have P0:HasDerivAt (fun x=>efPResidual (A.b x) A.k (A.j x)) 0 u:=by
    apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (extreme_ef_residuals F S s0 L X).1
  have V0:HasDerivAt (fun x=>efVResidual (A.b x) A.k (A.j x) (extremeVdd F s ψ ψd v vd x)) 0 u:=by
    apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (extreme_ef_residuals F S s0 L X).2
  exact ⟨P.unique P0,V.unique V0⟩

def extremeEFReadoutD (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):EFComponents:=
  let A:=extremeEFInput F s ψ ψd v vd
  efReadoutD (A.b u) A.k (A.j u) (extremePhiThird F s ψ ψd v vd u) (extremeVdd F s ψ ψd v vd u)

lemma extreme_ef_readoutD_metric (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1) (i j:Fin 4):
    HasDerivAt (fun x=>invariantMetricMatrix ((extremeEFInput F s ψ ψd v vd).output x) i j)
      (invariantMetricMatrix (extremeEFReadoutD F s ψ ψd v vd u) i j) u:=
  efReadoutD_metric_actual (extreme_ef_metric_jets F S s0 L U) i j

lemma extreme_ef_readoutD_gauge (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1) (i:Fin 4):
    HasDerivAt (fun x=>invariantMaxwellVector ((extremeEFInput F s ψ ψd v vd).output x) i)
      (invariantMaxwellVector (extremeEFReadoutD F s ψ ψd v vd u) i) u:=by
  have J:=extreme_ef_point_jets F S s0 L U
  fin_cases i
  · exact efGaugeV_deriv J
  · exact efGaugeU_deriv J
  · exact hasDerivAt_const u 0
  · exact hasDerivAt_const u 0

lemma extreme_RN_blackening (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) {u:ℝ}
    (U:u∈Ioo 0 1):RNBlackeningIdentity ((extremeEFInput F s ψ ψd v vd).b u):=by
  let A:=extremeEFInput F s ψ ψd v vd
  have E:(A.b u).fp=(fp 3 u:ℂ):=(extreme_background_coeffs F s ψ ψd v vd U).1
  change (u:ℂ)*(A.b u).fp=3*((f 3 u:ℂ)-1)+(3:ℂ)*(u:ℂ)^4
  rw [E]
  unfold fp f
  push_cast
  ring

def extremeEFSecondReadout (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):EFSecondReadoutJets:=
  ⟨extremeEFInput F s ψ ψd v vd,extremePhiThird F s ψ ψd v vd,
    extremeVdd F s ψ ψd v vd,extremeVThird F s ψ ψd v vd⟩

lemma extreme_ef_second_readout_valid (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    (extremeEFSecondReadout F s ψ ψd v vd).ValidAt u:=by
  let J:=extremeEFSecondReadout F s ψ ψd v vd
  let A:=J.A
  have eA:A=extremeEFInput F s ψ ψd v vd:=rfl
  have K:=extreme_ef_metric_jets F S s0 L U
  have R:=extremal_invariant_fourth_regular F.Kpos S s0 L
  have e:A.K=(F.K:ℂ):=extreme_ef_k F s ψ ψd v vd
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

lemma extreme_ef_vv_second_actual (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    let A:=extremeEFInput F s ψ ψd v vd
    HasDerivAt (fun x=>(extremeEFReadoutD F s ψ ψd v vd x).vv)
      (efVVDD (A.b u) A.k (A.j u) (extremePhiThird F s ψ ψd v vd u)
        (extremeVdd F s ψ ψd v vd u) (extremeVThird F s ψ ψd v vd u)) u:=by
  let J:=extremeEFSecondReadout F s ψ ψd v vd
  have K:=extreme_ef_second_readout_valid F S s0 L U
  have D:HasDerivAt J.VV.vel (J.VV.acc u) u:=(EFSecondReadoutJets.VV_valid K).second
  have q:=EFSecondReadoutJets.VV_eval J u K.H0 K.K0 K.q0
  rw [q.2.2] at D
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
  have O:=extreme_ef_second_readout_valid F S s0 L X
  exact (EFSecondReadoutJets.VV_eval J x O.H0 O.K0 O.q0).2.1.symm

lemma extreme_ef_vz_second_actual (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    let A:=extremeEFInput F s ψ ψd v vd
    HasDerivAt (fun x=>(extremeEFReadoutD F s ψ ψd v vd x).vz)
      (efVZDD (A.b u) A.k (A.j u) (extremePhiThird F s ψ ψd v vd u)
        (extremeVdd F s ψ ψd v vd u)) u:=by
  let J:=extremeEFSecondReadout F s ψ ψd v vd
  have K:=extreme_ef_second_readout_valid F S s0 L U
  have D:HasDerivAt J.VZ.vel (J.VZ.acc u) u:=(EFSecondReadoutJets.VZ_valid K).second
  have q:=EFSecondReadoutJets.VZ_eval J u K.H0 K.K0
  rw [q.2.2] at D
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
  have O:=extreme_ef_second_readout_valid F S s0 L X
  exact (EFSecondReadoutJets.VZ_eval J x O.H0 O.K0).2.1.symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
