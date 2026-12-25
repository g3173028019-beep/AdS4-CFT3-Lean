import AdS4CFT3.HydroElectricRNFiniteKPolarEFReadoutContinuous
import AdS4CFT3.HydroElectricRNFiniteKPolarEFClosedC2
/-!
# Two true radial derivatives of every regular EF field

Upgrade the previously checked continuity readout to actual C²
using the first and second derivative closure algebra. The
background denominator is required nonzero on (0,1], whereas
the blackening factor may vanish at the horizon. Once the
fourth invariant derivative is regular, all six nonzero EF
metric/Maxwell profiles and all zero components are C² through
the future horizon with their actual one-sided derivatives.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

structure EFReadoutC2OK (A:EFReadoutInput):Prop where
  a0:A.a≠0
  q0:A.q≠0
  H0:∀u∈Ioc (0:ℝ) 1,A.H u≠0
  fC:RadialC2 A.f
  HC:RadialC2 A.H
  phiC:RadialC2 A.φ
  phiDC:RadialC2 A.φd
  phiDDC:RadialC2 A.φdd
  vC:RadialC2 A.v
  vDC:RadialC2 A.vd

lemma EFReadoutC2OK.K0 {A:EFReadoutInput} (R:EFReadoutC2OK A):A.K≠0:=
  mul_ne_zero R.a0 (pow_ne_zero 2 R.q0)

lemma EFReadoutInput.xC2:RadialC2 (fun u:ℝ=>(u:ℂ)):=
  RadialC2.clock

lemma EFReadoutC2OK.HdC {A:EFReadoutInput} (R:EFReadoutC2OK A):
    RadialC2 (fun u=>(A.b u).Hd):=by
  change RadialC2 (fun u:ℝ=>(A.H u-A.K)/(u:ℂ)-4*A.a*(u:ℂ))
  have K:RadialC2 (fun _ :ℝ=>A.K):=RadialC2.const _
  exact ((R.HC.sub K).div EFReadoutInput.xC2
    (fun u U=>ofReal_ne_zero.mpr U.1.ne')).sub (EFReadoutInput.xC2.const_mul (4*A.a))

lemma EFReadoutC2OK.fpC {A:EFReadoutInput} (R:EFReadoutC2OK A):
    RadialC2 (fun u=>(A.b u).fp):=by
  change RadialC2 (fun u:ℝ=>(u:ℂ)*(A.K-A.H u))
  have K:RadialC2 (fun _ :ℝ=>A.K):=RadialC2.const _
  exact EFReadoutInput.xC2.mul (K.sub R.HC)

lemma EFReadoutInput.factorC2 (A:EFReadoutInput):
    RadialC2 (fun u=>radialFactor (A.b u)):=
  (((EFReadoutInput.xC2.pow 2).const_mul 4).div_const (A.q^2)).const_add 1

lemma vvPart_c2 {A:EFReadoutInput} (R:EFReadoutC2OK A):
    RadialC2 (fun u=>efVVPart (A.b u) A.k (A.j u)):=by
  have x:=EFReadoutInput.xC2
  have r:=A.factorC2
  have f:=R.fC
  have H:=R.HC
  have Hd:=R.HdC
  have H2:∀u∈Ioc (0:ℝ) 1,A.H u^2≠0:=fun u U=>pow_ne_zero 2 (R.H0 u U)
  have p:RadialC2 (fun u:ℝ=>2*A.s*(u:ℂ)/A.K-2*A.f u*radialFactor (A.b u)/A.H u):=
    ((x.const_mul (2*A.s)).div_const A.K).sub (((f.const_mul 2).mul r).div H R.H0)
  have q:RadialC2 (fun u:ℝ=>2*A.s/A.K+(u:ℂ)*(1+(A.K+4*A.a*(u:ℂ)^2)/A.H u)-
      2*A.f u*radialFactor (A.b u)*(A.b u).Hd/(A.H u)^2):=
    ((x.mul (((((x.pow 2).const_mul (4*A.a)).const_add A.K).div H R.H0).const_add 1)).const_add
      (2*A.s/A.K)).sub ((((f.const_mul 2).mul r).mul Hd).div (H.pow 2) H2)
  have v:RadialC2 (fun u:ℝ=> -4*(u:ℂ)^2/A.H u-8*A.f u*radialFactor (A.b u)/(A.H u)^2):=
    (((x.pow 2).const_mul (-4)).div H R.H0).sub (((f.const_mul 8).mul r).div (H.pow 2) H2)
  have d:RadialC2 (fun u:ℝ=>8*A.f u*(u:ℂ)/(A.H u*A.K)):=
    ((f.const_mul 8).mul x).div (H.mul_const A.K) (fun u U=>mul_ne_zero (R.H0 u U) R.K0)
  exact (((p.mul R.phiDC).add (q.mul R.phiC)).add (v.mul R.vC)).add (d.mul R.vDC)

lemma efUU_c2 {A:EFReadoutInput} (R:EFReadoutC2OK A):
    RadialC2 (fun u=>(A.output u).uu):=by
  have x:=EFReadoutInput.xC2
  have h:=R.HC
  have r:=A.factorC2
  exact (((((x.const_mul 2).div_const A.K).mul R.phiDDC).add
      (((RadialC2.const (4/A.K)).sub ((r.const_mul 4).div h R.H0)).mul R.phiDC)).sub
      ((((x.const_mul 16).div (h.mul_const (A.q^2))
        (fun u U=>mul_ne_zero (R.H0 u U) (pow_ne_zero 2 R.q0)))).mul R.phiC)).add
      ((((x.const_mul 16).div (h.mul_const A.K) (fun u U=>mul_ne_zero (R.H0 u U) R.K0))).mul R.vDC)

lemma efVV_c2 {A:EFReadoutInput} (R:EFReadoutC2OK A):
    RadialC2 (fun u=>(A.output u).vv):=
  (((EFReadoutInput.xC2.pow 2).neg.mul ((R.fpC.div_const 2).add_const A.s)).mul R.phiC).add
    (R.fC.mul (vvPart_c2 R))

lemma efVU_c2 {A:EFReadoutInput} (R:EFReadoutC2OK A):
    RadialC2 (fun u=>(A.output u).vu):=by
  have P:RadialC2 (fun u:ℝ=>(A.b u).Hd/A.H u*A.φ u+4*A.v u/A.H u+A.φd u):=
    (((R.HdC.div R.HC R.H0).mul R.phiC).add ((R.vC.const_mul 4).div R.HC R.H0)).add R.phiDC
  exact (((vvPart_c2 R).div_const 2).add ((R.fC.mul (efUU_c2 R)).div_const 2)).sub
    ((((EFReadoutInput.xC2.pow 2).div_const 2)).mul P)

lemma efVZ_c2 {A:EFReadoutInput} (R:EFReadoutC2OK A):
    RadialC2 (fun u=>(A.output u).vz):=by
  have x:=EFReadoutInput.xC2
  have P:RadialC2 (fun u:ℝ=>A.φd u+(A.b u).Hd/A.H u*A.φ u+4*A.v u/A.H u):=
    (R.phiDC.add ((R.HdC.div R.HC R.H0).mul R.phiC)).add ((R.vC.const_mul 4).div R.HC R.H0)
  exact ((((R.fC.mul_const A.k).mul x).div_const A.K).mul P).sub
    ((((x.const_mul A.w).div_const A.q).add (((x.pow 2).const_mul A.k).div_const 2)).mul R.phiC)

lemma efGaugeU_c2 {A:EFReadoutInput} (R:EFReadoutC2OK A):
    RadialC2 (fun u=>(A.output u).gaugeU):=
  R.vDC.neg.div_const A.K

lemma efGaugeV_c2 {A:EFReadoutInput} (R:EFReadoutC2OK A):
    RadialC2 (fun u=>(A.output u).gaugeV):=by
  have x:=EFReadoutInput.xC2
  have P:RadialC2 (fun u:ℝ=>(u:ℂ)*((A.b u).Hd/A.H u*A.φ u+A.φd u)+
      4*(u:ℂ)*A.v u/A.H u-A.vd u/A.a):=
    ((x.mul (((R.HdC.div R.HC R.H0).mul R.phiC).add R.phiDC)).add
      (((x.const_mul 4).mul R.vC).div R.HC R.H0)).sub (R.vDC.div_const A.a)
  exact (((R.fC.div_const (A.q^2)).mul P).sub
    (((x.mul R.phiC).sub (R.vC.div_const A.a)).const_mul (A.s/A.q^2))).sub
      ((((x.pow 2).const_mul A.a).div_const 2).mul R.phiC)

theorem all_ef_c2 {A:EFReadoutInput} (R:EFReadoutC2OK A):
    RadialC2 (fun u=>(A.output u).vv) ∧
    RadialC2 (fun u=>(A.output u).vu) ∧
    RadialC2 (fun u=>(A.output u).uu) ∧
    RadialC2 (fun u=>(A.output u).vz) ∧
    RadialC2 (fun u=>(A.output u).gaugeV) ∧
    RadialC2 (fun u=>(A.output u).gaugeU):=
  ⟨efVV_c2 R,efVU_c2 R,efUU_c2 R,efVZ_c2 R,efGaugeV_c2 R,efGaugeU_c2 R⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
