import AdS4CFT3.HydroElectricRNFiniteKPolarEFInvariantReadout
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
/-!
# Genuine continuity of the EF metric and Maxwell representative

On the interval (0,1] the common invariant denominator H is nonzero
and charge and momentum are nonzero constants. The finite invariant
jet readout therefore extends continuously to the physical future
horizon even though the Schwarz coordinate components need not.
This generic continuity step requires the actual continuous
EF second invariant derivative, not assumed regular component jets.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

structure EFReadoutInput where
  a : ℂ
  q : ℂ
  w : ℂ
  k : ℂ
  f : ℝ→ℂ
  H : ℝ→ℂ
  φ : ℝ→ℂ
  φd : ℝ→ℂ
  φdd : ℝ→ℂ
  v : ℝ→ℂ
  vd : ℝ→ℂ

def EFReadoutInput.K (A:EFReadoutInput):ℂ:=A.a*A.q^2
def EFReadoutInput.s (A:EFReadoutInput):ℂ:= -A.k*A.w/A.q

def EFReadoutInput.b (A:EFReadoutInput) (u:ℝ):Background:=
  ⟨A.a,A.q,A.w,u,A.f u,A.H u⟩
def EFReadoutInput.j (A:EFReadoutInput) (u:ℝ):EFInvariantJet:=
  ⟨A.φ u,A.φd u,A.φdd u,A.v u,A.vd u⟩

def EFReadoutInput.output (A:EFReadoutInput) (u:ℝ):EFComponents:=
  efReadout (A.b u) A.k (A.j u)

structure EFReadoutOK (A:EFReadoutInput):Prop where
  a0:A.a≠0
  q0:A.q≠0
  H0:∀u∈Ioc (0:ℝ) 1,A.H u≠0
  fC:ContinuousOn A.f (Ioc 0 1)
  HC:ContinuousOn A.H (Ioc 0 1)
  phiC:ContinuousOn A.φ (Ioc 0 1)
  phiDC:ContinuousOn A.φd (Ioc 0 1)
  phiDDC:ContinuousOn A.φdd (Ioc 0 1)
  vC:ContinuousOn A.v (Ioc 0 1)
  vDC:ContinuousOn A.vd (Ioc 0 1)

lemma EFReadoutOK.K0 {A:EFReadoutInput} (R:EFReadoutOK A):A.K≠0:=
  mul_ne_zero R.a0 (pow_ne_zero 2 R.q0)

lemma EFReadoutInput.xC:ContinuousOn (fun u:ℝ=>(u:ℂ)) (Ioc (0:ℝ) 1):=
  Complex.continuous_ofReal.continuousOn

lemma EFReadoutOK.HdC {A:EFReadoutInput} (R:EFReadoutOK A):
    ContinuousOn (fun u=>(A.b u).Hd) (Ioc 0 1):=by
  change ContinuousOn (fun u:ℝ=>(A.H u-A.K)/(u:ℂ)-4*A.a*(u:ℂ)) (Ioc 0 1)
  have K:ContinuousOn (fun _ :ℝ=>A.K) (Ioc 0 1):=continuousOn_const
  exact ((R.HC.sub K).div EFReadoutInput.xC
    (fun u U=>ofReal_ne_zero.mpr U.1.ne')).sub (EFReadoutInput.xC.const_mul (4*A.a))

lemma EFReadoutOK.fpC {A:EFReadoutInput} (R:EFReadoutOK A):
    ContinuousOn (fun u=>(A.b u).fp) (Ioc 0 1):=by
  change ContinuousOn (fun u:ℝ=>(u:ℂ)*(A.K-A.H u)) (Ioc 0 1)
  have K:ContinuousOn (fun _ :ℝ=>A.K) (Ioc 0 1):=continuousOn_const
  exact EFReadoutInput.xC.mul (K.sub R.HC)

lemma EFReadoutInput.factorC (A:EFReadoutInput):
    ContinuousOn (fun u=>radialFactor (A.b u)) (Ioc 0 1):=
  (((EFReadoutInput.xC.pow 2).const_mul 4).div_const (A.q^2)).const_add 1

lemma vvPart_cont {A:EFReadoutInput} (R:EFReadoutOK A):
    ContinuousOn (fun u=>efVVPart (A.b u) A.k (A.j u)) (Ioc 0 1):=by
  have x:=EFReadoutInput.xC
  have r:=A.factorC
  have f:=R.fC
  have H:=R.HC
  have Hd:=R.HdC
  have H2:∀u∈Ioc (0:ℝ) 1,A.H u^2≠0:=fun u U=>pow_ne_zero 2 (R.H0 u U)
  have p:ContinuousOn (fun u:ℝ=>2*A.s*(u:ℂ)/A.K-2*A.f u*radialFactor (A.b u)/A.H u) (Ioc 0 1):=
    ((x.const_mul (2*A.s)).div_const A.K).sub (((f.const_mul 2).mul r).div H R.H0)
  have q:ContinuousOn (fun u:ℝ=>2*A.s/A.K+(u:ℂ)*(1+(A.K+4*A.a*(u:ℂ)^2)/A.H u)-
      2*A.f u*radialFactor (A.b u)*(A.b u).Hd/(A.H u)^2) (Ioc 0 1):=
    ((x.mul (((((x.pow 2).const_mul (4*A.a)).const_add A.K).div H R.H0).const_add 1)).const_add
      (2*A.s/A.K)).sub ((((f.const_mul 2).mul r).mul Hd).div (H.pow 2) H2)
  have v:ContinuousOn (fun u:ℝ=> -4*(u:ℂ)^2/A.H u-8*A.f u*radialFactor (A.b u)/(A.H u)^2) (Ioc 0 1):=
    (((x.pow 2).const_mul (-4)).div H R.H0).sub (((f.const_mul 8).mul r).div (H.pow 2) H2)
  have d:ContinuousOn (fun u:ℝ=>8*A.f u*(u:ℂ)/(A.H u*A.K)) (Ioc 0 1):=
    ((f.const_mul 8).mul x).div (H.mul_const A.K) (fun u U=>mul_ne_zero (R.H0 u U) R.K0)
  exact (((p.mul R.phiDC).add (q.mul R.phiC)).add (v.mul R.vC)).add (d.mul R.vDC)

lemma efUU_cont {A:EFReadoutInput} (R:EFReadoutOK A):
    ContinuousOn (fun u=>(A.output u).uu) (Ioc 0 1):=by
  have x:=EFReadoutInput.xC
  have h:=R.HC
  have r:=A.factorC
  exact (((((x.const_mul 2).div_const A.K).mul R.phiDDC).add
      (((continuousOn_const : ContinuousOn (fun _ : ℝ=>4/A.K) (Ioc 0 1)).sub ((r.const_mul 4).div h R.H0)).mul R.phiDC)).sub
      ((((x.const_mul 16).div (h.mul_const (A.q^2))
        (fun u U=>mul_ne_zero (R.H0 u U) (pow_ne_zero 2 R.q0)))).mul R.phiC)).add
      ((((x.const_mul 16).div (h.mul_const A.K) (fun u U=>mul_ne_zero (R.H0 u U) R.K0))).mul R.vDC)

lemma efVV_cont {A:EFReadoutInput} (R:EFReadoutOK A):
    ContinuousOn (fun u=>(A.output u).vv) (Ioc 0 1):=
  (((EFReadoutInput.xC.pow 2).neg.mul ((R.fpC.div_const 2).add_const A.s)).mul R.phiC).add
    (R.fC.mul (vvPart_cont R))

lemma efVU_cont {A:EFReadoutInput} (R:EFReadoutOK A):
    ContinuousOn (fun u=>(A.output u).vu) (Ioc 0 1):=by
  have P:ContinuousOn (fun u:ℝ=>(A.b u).Hd/A.H u*A.φ u+4*A.v u/A.H u+A.φd u) (Ioc 0 1):=
    (((R.HdC.div R.HC R.H0).mul R.phiC).add ((R.vC.const_mul 4).div R.HC R.H0)).add R.phiDC
  exact (((vvPart_cont R).div_const 2).add ((R.fC.mul (efUU_cont R)).div_const 2)).sub
    ((((EFReadoutInput.xC.pow 2).div_const 2)).mul P)

lemma efVZ_cont {A:EFReadoutInput} (R:EFReadoutOK A):
    ContinuousOn (fun u=>(A.output u).vz) (Ioc 0 1):=by
  have x:=EFReadoutInput.xC
  have P:ContinuousOn (fun u:ℝ=>A.φd u+(A.b u).Hd/A.H u*A.φ u+4*A.v u/A.H u) (Ioc 0 1):=
    (R.phiDC.add ((R.HdC.div R.HC R.H0).mul R.phiC)).add ((R.vC.const_mul 4).div R.HC R.H0)
  exact ((((R.fC.mul_const A.k).mul x).div_const A.K).mul P).sub
    ((((x.const_mul A.w).div_const A.q).add (((x.pow 2).const_mul A.k).div_const 2)).mul R.phiC)

lemma efGaugeU_cont {A:EFReadoutInput} (R:EFReadoutOK A):
    ContinuousOn (fun u=>(A.output u).gaugeU) (Ioc 0 1):=
  R.vDC.neg.div_const A.K

lemma efGaugeV_cont {A:EFReadoutInput} (R:EFReadoutOK A):
    ContinuousOn (fun u=>(A.output u).gaugeV) (Ioc 0 1):=by
  have x:=EFReadoutInput.xC
  have P:ContinuousOn (fun u:ℝ=>(u:ℂ)*((A.b u).Hd/A.H u*A.φ u+A.φd u)+
      4*(u:ℂ)*A.v u/A.H u-A.vd u/A.a) (Ioc 0 1):=
    ((x.mul (((R.HdC.div R.HC R.H0).mul R.phiC).add R.phiDC)).add
      (((x.const_mul 4).mul R.vC).div R.HC R.H0)).sub (R.vDC.div_const A.a)
  exact (((R.fC.div_const (A.q^2)).mul P).sub
    (((x.mul R.phiC).sub (R.vC.div_const A.a)).const_mul (A.s/A.q^2))).sub
      ((((x.pow 2).const_mul A.a).div_const 2).mul R.phiC)

theorem all_ef_continuous {A:EFReadoutInput} (R:EFReadoutOK A):
    ContinuousOn (fun u=>(A.output u).vv) (Ioc 0 1) ∧
    ContinuousOn (fun u=>(A.output u).vu) (Ioc 0 1) ∧
    ContinuousOn (fun u=>(A.output u).uu) (Ioc 0 1) ∧
    ContinuousOn (fun u=>(A.output u).vz) (Ioc 0 1) ∧
    ContinuousOn (fun u=>(A.output u).gaugeV) (Ioc 0 1) ∧
    ContinuousOn (fun u=>(A.output u).gaugeU) (Ioc 0 1):=
  ⟨efVV_cont R,efVU_cont R,efUU_cont R,efVZ_cont R,efGaugeV_cont R,efGaugeU_cont R⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
