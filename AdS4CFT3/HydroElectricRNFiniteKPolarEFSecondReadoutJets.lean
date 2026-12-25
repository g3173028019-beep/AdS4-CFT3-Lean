import AdS4CFT3.HydroElectricRNFiniteKPolarEFRadialJet2
import AdS4CFT3.HydroElectricRNFiniteKPolarEFMetricSecondTime
/-!
# Exact second-order jet realization of the temporal EF fields

The regular EF time-time and time-longitudinal field formulas
are evaluated in the genuine second-order radial jet algebra.
Their derivatives thus arise from the actual profiles, and
the explicit second derivative formulas used in the direct
Einstein constraints can be verified against this calculus.
-/
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

structure EFSecondReadoutJets where
  A:EFReadoutInput
  φddd:ℝ→ℂ
  vdd:ℝ→ℂ
  vddd:ℝ→ℂ

namespace EFSecondReadoutJets
def c (z:ℂ):RadialJet2:=RadialJet2.const z
def x:RadialJet2:=RadialJet2.clock
def fJ (J:EFSecondReadoutJets):RadialJet2:=
  ⟨J.A.f,fun u=>(J.A.b u).fp,fun u=>(J.A.b u).fpp⟩
def fpJ (J:EFSecondReadoutJets):RadialJet2:=
  ⟨fun u=>(J.A.b u).fp,fun u=>(J.A.b u).fpp,fun u=>backgroundFppD (J.A.b u)⟩
def HJ (J:EFSecondReadoutJets):RadialJet2:=
  ⟨J.A.H,fun u=>(J.A.b u).Hd,fun u=>(J.A.b u).Hdd⟩
def HdJ (J:EFSecondReadoutJets):RadialJet2:=
  ⟨fun u=>(J.A.b u).Hd,fun u=>(J.A.b u).Hdd,fun _=>0⟩
def phiJ (J:EFSecondReadoutJets):RadialJet2:=⟨J.A.φ,J.A.φd,J.A.φdd⟩
def phidJ (J:EFSecondReadoutJets):RadialJet2:=⟨J.A.φd,J.A.φdd,J.φddd⟩
def vJ (J:EFSecondReadoutJets):RadialJet2:=⟨J.A.v,J.A.vd,J.vdd⟩
def vdJ (J:EFSecondReadoutJets):RadialJet2:=⟨J.A.vd,J.vdd,J.vddd⟩

def R (J:EFSecondReadoutJets):RadialJet2:=c 1+c 4*x*x/c (J.A.q^2)
def T (J:EFSecondReadoutJets):RadialJet2:=
  J.HdJ/J.HJ*J.phiJ+c 4*J.vJ/J.HJ+J.phidJ
def Ld (J:EFSecondReadoutJets):RadialJet2:=
  c (2*J.A.s/J.A.K)*x-c 2*J.fJ*J.R/J.HJ
def Lp (J:EFSecondReadoutJets):RadialJet2:=
  c (2*J.A.s/J.A.K)+x*(c 1+(c J.A.K+c (4*J.A.a)*x*x)/J.HJ)-
    c 2*J.fJ*J.R*J.HdJ/(J.HJ*J.HJ)
def Lv (J:EFSecondReadoutJets):RadialJet2:=
  -c 4*x*x/J.HJ-c 8*J.fJ*J.R/(J.HJ*J.HJ)
def Lvd (J:EFSecondReadoutJets):RadialJet2:=
  c 8*J.fJ*x/(J.HJ*c J.A.K)
def L (J:EFSecondReadoutJets):RadialJet2:=
  J.Ld*J.phidJ+J.Lp*J.phiJ+J.Lv*J.vJ+J.Lvd*J.vdJ
def VV (J:EFSecondReadoutJets):RadialJet2:=
  -(x*x*(J.fpJ/c 2+c J.A.s))*J.phiJ+J.fJ*J.L
def VZ (J:EFSecondReadoutJets):RadialJet2:=
  J.fJ*c J.A.k*x/c J.A.K*J.T-(c (J.A.w/J.A.q)*x+c (J.A.k/2)*x*x)*J.phiJ

structure ValidAt (J:EFSecondReadoutJets) (u:ℝ):Prop where
  H0:J.A.H u≠0
  K0:J.A.K≠0
  q0:J.A.q≠0
  f:J.fJ.Valid u
  fp:J.fpJ.Valid u
  H:J.HJ.Valid u
  Hd:J.HdJ.Valid u
  phi:J.phiJ.Valid u
  phid:J.phidJ.Valid u
  v:J.vJ.Valid u
  vd:J.vdJ.Valid u

lemma R_valid {J:EFSecondReadoutJets} {u:ℝ} (K:J.ValidAt u):J.R.Valid u:=by
  have X:=RadialJet2.valid_clock u
  unfold R c x
  apply (RadialJet2.valid_const 1 u).add
  apply ((RadialJet2.valid_const 4 u).mul X |>.mul X).div
  · exact RadialJet2.valid_const _ _
  · exact pow_ne_zero 2 K.q0

lemma T_valid {J:EFSecondReadoutJets} {u:ℝ} (K:J.ValidAt u):J.T.Valid u:=by
  unfold T
  exact (((K.Hd.div K.H K.H0).mul K.phi).add
    (((RadialJet2.valid_const 4 u).mul K.v).div K.H K.H0)).add K.phid

lemma Ld_valid {J:EFSecondReadoutJets} {u:ℝ} (K:J.ValidAt u):J.Ld.Valid u:=by
  unfold Ld
  exact ((RadialJet2.valid_const _ u).mul (RadialJet2.valid_clock u)).sub
    ((((RadialJet2.valid_const 2 u).mul K.f).mul (R_valid K)).div K.H K.H0)

lemma Lp_valid {J:EFSecondReadoutJets} {u:ℝ} (K:J.ValidAt u):J.Lp.Valid u:=by
  unfold Lp
  have X:=RadialJet2.valid_clock u
  have N: (J.HJ*J.HJ).val u≠0:=mul_ne_zero K.H0 K.H0
  exact ((RadialJet2.valid_const _ u).add
    (X.mul ((RadialJet2.valid_const 1 u).add
      (((RadialJet2.valid_const _ u).add (((RadialJet2.valid_const _ u).mul X).mul X)).div K.H K.H0)))).sub
      (((((RadialJet2.valid_const 2 u).mul K.f).mul (R_valid K)).mul K.Hd).div (K.H.mul K.H) N)

lemma Lv_valid {J:EFSecondReadoutJets} {u:ℝ} (K:J.ValidAt u):J.Lv.Valid u:=by
  unfold Lv
  have X:=RadialJet2.valid_clock u
  have N: (J.HJ*J.HJ).val u≠0:=mul_ne_zero K.H0 K.H0
  exact ((((RadialJet2.valid_const 4 u).neg.mul X).mul X).div K.H K.H0).sub
    ((((RadialJet2.valid_const 8 u).mul K.f).mul (R_valid K)).div (K.H.mul K.H) N)

lemma Lvd_valid {J:EFSecondReadoutJets} {u:ℝ} (K:J.ValidAt u):J.Lvd.Valid u:=by
  unfold Lvd
  exact (((RadialJet2.valid_const 8 u).mul K.f).mul (RadialJet2.valid_clock u)).div
    (K.H.mul (RadialJet2.valid_const _ u)) (mul_ne_zero K.H0 K.K0)

lemma L_valid {J:EFSecondReadoutJets} {u:ℝ} (K:J.ValidAt u):J.L.Valid u:=
  ((((Ld_valid K).mul K.phid).add ((Lp_valid K).mul K.phi)).add ((Lv_valid K).mul K.v)).add
    ((Lvd_valid K).mul K.vd)

lemma VV_valid {J:EFSecondReadoutJets} {u:ℝ} (K:J.ValidAt u):J.VV.Valid u:=by
  unfold VV
  have X:=RadialJet2.valid_clock u
  exact (((X.mul X).mul ((K.fp.div (RadialJet2.valid_const 2 u) (by norm_num [c,RadialJet2.const])).add
    (RadialJet2.valid_const _ u))).neg.mul K.phi).add (K.f.mul (L_valid K))

lemma VZ_valid {J:EFSecondReadoutJets} {u:ℝ} (K:J.ValidAt u):J.VZ.Valid u:=by
  unfold VZ
  have X:=RadialJet2.valid_clock u
  exact ((((K.f.mul (RadialJet2.valid_const _ u)).mul X).div (RadialJet2.valid_const _ _) K.K0).mul
    (T_valid K)).sub (((RadialJet2.valid_const _ _).mul X |>.add (((RadialJet2.valid_const _ _).mul X).mul X)).mul K.phi)

end EFSecondReadoutJets
end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
