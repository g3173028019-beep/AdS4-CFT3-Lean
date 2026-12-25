import AdS4CFT3.HydroElectricRNDyonicCompactMasterODE
import AdS4CFT3.HydroElectricRNDyonicGenericAngle
import AdS4CFT3.HydroElectricRNDyonicOddBoundaryAdmittance
/-!
# Holomorphic physical polar/axial UV traces from the same incoming doublet

At fixed total charge Q²=3/5 (r_h=1), the central metric and both
master systems are independent of the electric/magnetic orientation.
The functions here are evaluations and radial averages of the actual
compact ingoing wave. All square roots cancel in the descended chart.
-/
noncomputable section
open Complex Set Filter
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
open AdS4CFT3.Planar SeedMoment
open Longitudinal Longitudinal.Orientation Longitudinal.Collision Longitudinal.MagneticCrossing
def u0:Dom:=⟨0,by norm_num⟩
def u1:Dom:=⟨1,by norm_num⟩
def C:ℂ:=(χ:ℂ)
def K (p:Param):ℂ:= -C+5/12*p.1
def S (p:Param):ℂ:=C/2+p.2

def ve (p:Param):ℂ:=eve p u0
def vo (p:Param):ℂ:=odd p u0
def pe (p:Param):ℂ:=eveP p u0
def po (p:Param):ℂ:=oddP p u0
def ie (p:Param):ℂ:=primitive (eve p) u0
def io (p:Param):ℂ:=primitive (odd p) u0
def le (p:Param):ℂ:=K p*ve p+2*(C*ie p+p.1*io p)
def lo (p:Param):ℂ:=K p*vo p+2*(C*io p+ie p)
def me (p:Param):ℂ:=K p*pe p-(C*ve p+p.1*vo p)
def mo (p:Param):ℂ:=K p*po p-(C*vo p+ve p)

def xo (p:Param):ℂ:=K p^2/(2*(C^2-p.1))
def xe (p:Param):ℂ:=S p-C*xo p
def A (p:Param):ℂ:= -2*S p*(5/12*p.1)+xe p*le p+p.1*xo p*lo p
def B (p:Param):ℂ:= -2*S p+xe p*lo p+xo p*le p
def sig (p:Param):ℂ:=xe p*me p+p.1*xo p*mo p-S p*A p
def oddSig (p:Param):ℂ:=xe p*mo p+xo p*me p-S p*B p

def axial (p:Param):Traces:=⟨p.1,pe p,po p,ve p,vo p⟩
def U (p:Param):ℂ:=Odd.conductivity (axial p) C (S p)
def chart (γ:ℝ):Chart where
  η:=Prod.fst; A:=A; B:=B; D:=sig; F:=oddSig; K:=K; C:=C
  UX:=fun p=>U p*(-(γ:ℂ)*S p)

lemma C0:C≠0:=by norm_num [C,χ]
lemma ka:AnalyticAt ℂ K 0:=analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_fst)
lemma sa:AnalyticAt ℂ S 0:=analyticAt_const.fun_add analyticAt_snd

lemma jets:
    AnalyticAt ℂ ve 0 ∧AnalyticAt ℂ vo 0 ∧AnalyticAt ℂ pe 0 ∧AnalyticAt ℂ po 0 ∧
    AnalyticAt ℂ ie 0 ∧AnalyticAt ℂ io 0:=by
  let ev:X→L[ℂ]ℂ:=ContinuousMap.evalCLM ℂ u0
  obtain ⟨a,b,c,d⟩:=analytic_fields
  exact ⟨(ev.analyticAt _).comp a,(ev.analyticAt _).comp b,
    (ev.analyticAt _).comp c,(ev.analyticAt _).comp d,
    (ev.analyticAt _).comp ((primitive.analyticAt _).comp a),
    (ev.analyticAt _).comp ((primitive.analyticAt _).comp b)⟩

lemma mixed:
    AnalyticAt ℂ le 0 ∧AnalyticAt ℂ lo 0 ∧AnalyticAt ℂ me 0 ∧AnalyticAt ℂ mo 0:=by
  obtain ⟨a,b,c,d,e,f⟩:=jets
  exact ⟨(ka.fun_mul a).fun_add (analyticAt_const.fun_mul ((analyticAt_const.fun_mul e).fun_add (analyticAt_fst.fun_mul f))),
    (ka.fun_mul b).fun_add (analyticAt_const.fun_mul ((analyticAt_const.fun_mul f).fun_add e)),
    (ka.fun_mul c).fun_sub ((analyticAt_const.fun_mul a).fun_add (analyticAt_fst.fun_mul b)),
    (ka.fun_mul d).fun_sub ((analyticAt_const.fun_mul b).fun_add a)⟩

lemma unscaled:
    AnalyticAt ℂ A 0 ∧AnalyticAt ℂ B 0 ∧AnalyticAt ℂ sig 0 ∧AnalyticAt ℂ oddSig 0:=by
  obtain ⟨l,o,m,n⟩:=mixed
  have x:AnalyticAt ℂ xo 0:=(ka.pow 2).fun_div (analyticAt_const.fun_mul
    (analyticAt_const.fun_sub analyticAt_fst)) (by change 2*(C^2-0)≠0;simp [C0])
  have y:AnalyticAt ℂ xe 0:=sa.fun_sub (analyticAt_const.fun_mul x)
  have a:AnalyticAt ℂ A 0:=(((analyticAt_const.fun_mul sa).fun_mul
    (analyticAt_const.fun_mul analyticAt_fst)).fun_add (y.fun_mul l)).fun_add ((analyticAt_fst.fun_mul x).fun_mul o)
  have b:AnalyticAt ℂ B 0:=((analyticAt_const.fun_mul sa).fun_add (y.fun_mul o)).fun_add (x.fun_mul l)
  exact ⟨a,b,((y.fun_mul m).fun_add ((analyticAt_fst.fun_mul x).fun_mul n)).fun_sub (sa.fun_mul a),
    ((y.fun_mul n).fun_add (x.fun_mul m)).fun_sub (sa.fun_mul b)⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
