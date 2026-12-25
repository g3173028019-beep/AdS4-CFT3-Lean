import AdS4CFT3.HydroElectricRNFiniteKPolarEFSecondReadoutEvaluation
import AdS4CFT3.HydroElectricRNFiniteKPolarEFActualJetPack
/-!
# Local actual all-component EF second-order jets

The temporal and longitudinal EF readout formulas already
have a true radial jet algebra. Extend this same algebra to
the remaining regular metric and Maxwell coordinates, with
one additional actual fourth invariant derivative. Unlike
a closed-horizon C² package, only true derivatives on the
open exterior are required. This is suitable for arbitrary
actual static extremal decaying branches with a singular
ordinary tip derivative.
-/
noncomputable section
set_option maxHeartbeats 400000
open Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
open EFSecondReadoutJets

structure EFExteriorReadoutJets where
  J:EFSecondReadoutJets
  φdddd:ℝ→ℂ

namespace EFExteriorReadoutJets

def phiddJ (E:EFExteriorReadoutJets):RadialJet2:=⟨E.J.A.φdd,E.J.φddd,E.φdddd⟩
def UU (E:EFExteriorReadoutJets):RadialJet2:=
  let J:=E.J
  c 2*x/c J.A.K*E.phiddJ+(c (4/J.A.K)-c 4*J.R/J.HJ)*J.phidJ-
    c 16*x/(J.HJ*c (J.A.q^2))*J.phiJ+c 16*x/(J.HJ*c J.A.K)*J.vdJ
def VU (E:EFExteriorReadoutJets):RadialJet2:=
  E.J.L/c 2+E.J.fJ*E.UU/c 2-x*x/c 2*E.J.T
def GV (E:EFExteriorReadoutJets):RadialJet2:=
  let J:=E.J
  J.fJ/c (J.A.q^2)*(x*(J.HdJ/J.HJ*J.phiJ+J.phidJ)+c 4*x*J.vJ/J.HJ-J.vdJ/c J.A.a)-
    c (J.A.s/J.A.q^2)*(x*J.phiJ-J.vJ/c J.A.a)-c J.A.a*x*x/c 2*J.phiJ
def GU (E:EFExteriorReadoutJets):RadialJet2:= -E.J.vdJ/c E.J.A.K

structure ValidAt (E:EFExteriorReadoutJets) (u:ℝ):Prop where
  core:E.J.ValidAt u
  phi2:E.phiddJ.Valid u
  a0:E.J.A.a≠0

lemma UU_valid {E:EFExteriorReadoutJets} {u:ℝ} (A:E.ValidAt u):E.UU.Valid u:=by
  unfold UU
  have X:=RadialJet2.valid_clock u
  have K:=A.core
  have k:=RadialJet2.valid_const E.J.A.K u
  have q:=RadialJet2.valid_const (E.J.A.q^2) u
  have Hk:(E.J.HJ*c E.J.A.K).val u≠0:=mul_ne_zero K.H0 K.K0
  have Hq:(E.J.HJ*c (E.J.A.q^2)).val u≠0:=mul_ne_zero K.H0 (pow_ne_zero 2 K.q0)
  exact (((((RadialJet2.valid_const 2 u).mul X).div k K.K0).mul A.phi2).add
    (((RadialJet2.valid_const _ u).sub (((RadialJet2.valid_const 4 u).mul (R_valid K)).div K.H K.H0)).mul K.phid)).sub
    ((((RadialJet2.valid_const 16 u).mul X).div (K.H.mul q) Hq).mul K.phi) |>.add
    ((((RadialJet2.valid_const 16 u).mul X).div (K.H.mul k) Hk).mul K.vd)

lemma VU_valid {E:EFExteriorReadoutJets} {u:ℝ} (A:E.ValidAt u):E.VU.Valid u:=by
  unfold VU
  have X:=RadialJet2.valid_clock u
  have C:=RadialJet2.valid_const (2:ℂ) u
  have C0:(c 2).val u≠0:=by norm_num [c,RadialJet2.const]
  exact (((L_valid A.core).div C C0).add ((A.core.f.mul (UU_valid A)).div C C0)).sub
    (((X.mul X).div C C0).mul (T_valid A.core))

lemma GV_valid {E:EFExteriorReadoutJets} {u:ℝ} (A:E.ValidAt u):E.GV.Valid u:=by
  unfold GV
  have X:=RadialJet2.valid_clock u
  have K:=A.core
  have q:=RadialJet2.valid_const (E.J.A.q^2) u
  have aa:=RadialJet2.valid_const E.J.A.a u
  have q0:(c (E.J.A.q^2)).val u≠0:=pow_ne_zero 2 K.q0
  have a0:(c E.J.A.a).val u≠0:=A.a0
  have C:=RadialJet2.valid_const (2:ℂ) u
  have C0:(c 2).val u≠0:=by norm_num [c,RadialJet2.const]
  exact (((K.f.div q q0).mul
    (((X.mul (((K.Hd.div K.H K.H0).mul K.phi).add K.phid)).add
      ((((RadialJet2.valid_const 4 u).mul X).mul K.v).div K.H K.H0)).sub (K.vd.div aa a0))).sub
    ((RadialJet2.valid_const _ u).mul ((X.mul K.phi).sub (K.v.div aa a0)))).sub
    (((((RadialJet2.valid_const E.J.A.a u).mul X).mul X).div C C0).mul K.phi)

lemma GU_valid {E:EFExteriorReadoutJets} {u:ℝ} (A:E.ValidAt u):E.GU.Valid u:=
  A.core.vd.neg.div (RadialJet2.valid_const E.J.A.K u) A.core.K0

def slope (E:EFExteriorReadoutJets) (u:ℝ):EFComponents:=
  ⟨E.J.VV.vel u,E.VU.vel u,E.UU.vel u,E.J.VZ.vel u,E.GV.vel u,E.GU.vel u⟩
def second (E:EFExteriorReadoutJets) (u:ℝ):EFComponents:=
  ⟨E.J.VV.acc u,E.VU.acc u,E.UU.acc u,E.J.VZ.acc u,E.GV.acc u,E.GU.acc u⟩

lemma UU_value (E:EFExteriorReadoutJets) (u:ℝ) (A:E.ValidAt u):
    E.UU.val u=efUU (E.J.A.b u) (E.J.A.j u):=by
  unfold UU efUU
  simp [EFSecondReadoutJets.c,EFSecondReadoutJets.x,EFSecondReadoutJets.R,HJ,phiJ,phidJ,vdJ,phiddJ,
    EFReadoutInput.j,EFReadoutInput.b,EFReadoutInput.K,Background.K,radialFactor]
  ring_nf

lemma VU_value (E:EFExteriorReadoutJets) (u:ℝ) (A:E.ValidAt u):
    E.VU.val u=efVU (E.J.A.b u) E.J.A.k (E.J.A.j u):=by
  obtain ⟨L,_,_⟩:=L_eval E.J u A.core.H0 A.core.K0 A.core.q0
  obtain ⟨T,_,_⟩:=T_eval E.J u A.core.H0
  unfold VU efVU
  simp [c,x,L,T,UU_value E u A,fJ,phiAux]
  rw [show (E.J.A.b u).x=(u:ℂ) from rfl,show (E.J.A.b u).f=E.J.A.f u from rfl]
  ring

lemma GV_value (E:EFExteriorReadoutJets) (u:ℝ) (A:E.ValidAt u):
    E.GV.val u=efGaugeV (E.J.A.b u) E.J.A.k (E.J.A.j u):=by
  unfold GV efGaugeV
  simp [c,x,fJ,HJ,HdJ,phiJ,phidJ,vJ,vdJ,EFReadoutInput.j,EFReadoutInput.b,
    EFReadoutInput.K,EFReadoutInput.s,efFrequency,Background.K]
  ring_nf

lemma GU_value (E:EFExteriorReadoutJets) (u:ℝ):
    E.GU.val u=efGaugeU (E.J.A.b u) (E.J.A.j u):=by
  unfold GU efGaugeU
  simp [c,vdJ,EFReadoutInput.K,EFReadoutInput.b,EFReadoutInput.j,Background.K,div_eq_mul_inv,mul_inv_rev]

theorem exterior_component_jets (E:EFExteriorReadoutJets)
    (A:∀u∈Ioo (0:ℝ) 1,E.ValidAt u):
    ActualEFComponentJets E.J.A E.slope E.second:=by
  have vv:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>(E.J.A.output x).vv) (E.slope u).vv u:=by
    intro u U
    apply (VV_valid (A u U).core).first.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
    exact (VV_eval E.J v (A v V).core.H0 (A v V).core.K0 (A v V).core.q0).1.symm
  have vu:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>(E.J.A.output x).vu) (E.slope u).vu u:=by
    intro u U
    apply (VU_valid (A u U)).first.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
    exact (VU_value E v (A v V)).symm
  have uu:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>(E.J.A.output x).uu) (E.slope u).uu u:=by
    intro u U
    apply (UU_valid (A u U)).first.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
    exact (UU_value E v (A v V)).symm
  have vz:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>(E.J.A.output x).vz) (E.slope u).vz u:=by
    intro u U
    apply (VZ_valid (A u U).core).first.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
    exact (VZ_eval E.J v (A v V).core.H0 (A v V).core.K0).1.symm
  have gv:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>(E.J.A.output x).gaugeV) (E.slope u).gaugeV u:=by
    intro u U
    apply (GV_valid (A u U)).first.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
    exact (GV_value E v (A v V)).symm
  have gu:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>(E.J.A.output x).gaugeU) (E.slope u).gaugeU u:=by
    intro u U
    apply (GU_valid (A u U)).first.congr_of_eventuallyEq
    exact Eventually.of_forall (fun x=>(GU_value E x).symm)
  refine ⟨?_,?_,?_,?_⟩
  · intro u U i j
    by_cases h:i=0∧j=0
    · simpa only [invariantMetricMatrix,ite_eq_left h] using vv u U
    by_cases h1:(i=0∧j=1)∨(i=1∧j=0)
    · simpa only [invariantMetricMatrix,ite_eq_right h,ite_eq_left h1] using vu u U
    by_cases h2:i=1∧j=1
    · simpa only [invariantMetricMatrix,ite_eq_right h,ite_eq_right h1,ite_eq_left h2] using uu u U
    by_cases h3:(i=0∧j=2)∨(i=2∧j=0)
    · simpa only [invariantMetricMatrix,ite_eq_right h,ite_eq_right h1,ite_eq_right h2,ite_eq_left h3] using vz u U
    · simp only [invariantMetricMatrix,ite_eq_right h,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3]
      exact hasDerivAt_const u 0
  · intro u U i j
    by_cases h:i=0∧j=0
    · simpa only [invariantMetricMatrix,ite_eq_left h,slope,second] using (VV_valid (A u U).core).second
    by_cases h1:(i=0∧j=1)∨(i=1∧j=0)
    · simpa only [invariantMetricMatrix,ite_eq_right h,ite_eq_left h1,slope,second] using (VU_valid (A u U)).second
    by_cases h2:i=1∧j=1
    · simpa only [invariantMetricMatrix,ite_eq_right h,ite_eq_right h1,ite_eq_left h2,slope,second] using (UU_valid (A u U)).second
    by_cases h3:(i=0∧j=2)∨(i=2∧j=0)
    · simpa only [invariantMetricMatrix,ite_eq_right h,ite_eq_right h1,ite_eq_right h2,ite_eq_left h3,slope,second] using (VZ_valid (A u U).core).second
    · simp only [invariantMetricMatrix,ite_eq_right h,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3]
      exact hasDerivAt_const u 0
  · intro u U i
    by_cases h:i=0
    · simpa only [invariantMaxwellVector,ite_eq_left h] using gv u U
    by_cases h1:i=1
    · simpa only [invariantMaxwellVector,ite_eq_right h,ite_eq_left h1] using gu u U
    · simp only [invariantMaxwellVector,ite_eq_right h,ite_eq_right h1]
      exact hasDerivAt_const u 0
  · intro u U i
    by_cases h:i=0
    · simpa only [invariantMaxwellVector,ite_eq_left h,slope,second] using (GV_valid (A u U)).second
    by_cases h1:i=1
    · simpa only [invariantMaxwellVector,ite_eq_right h,ite_eq_left h1,slope,second] using (GU_valid (A u U)).second
    · simp only [invariantMaxwellVector,ite_eq_right h,ite_eq_right h1]
      exact hasDerivAt_const u 0

end EFExteriorReadoutJets
end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
