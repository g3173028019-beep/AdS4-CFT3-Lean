import AdS4CFT3.HorizonRNSeedBound
import AdS4CFT3.HorizonRNStationaryInverse
/-! # Holomorphic fixed-frequency slice through the coalescing elastic modes
Both branches now solve the same-frequency radial problem with an analytic
potential and a common exact center seed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Exceptional.Fixed
open Mode Angular Skipping
def line(t:ℂ):Pm:=(kval t,co t,κ a)
def pot(t:ℂ):Kernel.X:=W ah (line t)
def H(t:ℂ):Kernel.X:=sol ah (line t)
lemma line0:line 0=Mode.star a:=by unfold line kval co Mode.star;rw[zeroK,zeroc]
lemma lc:Continuous line:=((kcont a).prodMk ((ccont a).prodMk continuous_const))
lemma allowed:∀ᶠt in 𝓝 0,ok ah (line t):=by
 have h:=lc.continuousAt (x:=0) |>.tendsto;rw[line0] at h;exact h.eventually (neighborhood ah)
lemma kfreq:0≤(κ a).re:=by rw[kE,Complex.ofReal_re];exact (krP ah).le
lemma pform(t:ℂ):pot t=seed ah^2*((5/12*t^2) • (1:Kernel.X)-t • U):=by
 unfold pot W line;dsimp only;rw[Kform,cform]
 have c:(chi a:ℂ)=12/5:=by norm_num[chi,a]
 rw[c,sub_self,mul_zero];ext u;simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,smul_eq_mul];ring
lemma pAna:AnalyticAt ℂ pot 0:=by
 rw[show pot=(fun t:ℂ=>seed ah^2*((5/12*t^2) • (1:Kernel.X)-t • U)) from funext pform]
 exact analyticAt_const.fun_mul (((analyticAt_const.fun_mul (analyticAt_id.pow 2)).fun_smul analyticAt_const).fun_sub (analyticAt_id.fun_smul analyticAt_const))
lemma Hanalytic:AnalyticAt ℂ H 0:=by
 apply Kernel.fixed_analytic ah kfreq (invSeed ah) pAna
 unfold pot;rw[line0,w0]
lemma za:AnalyticAt ℂ (fun t=>z ah (line t) 0) 0:=by
 have e:=((ContinuousMap.evalCLM ℂ (DC.clip 0) : Kernel.X→L[ℂ]ℂ).analyticAt _).comp Hanalytic
 apply e.congr;filter_upwards [allowed] with t h using z_eq ah h (by norm_num)
lemma ya:AnalyticAt ℂ (fun t=>fld ah (line t) 0) 0:=analyticAt_const.fun_mul za
lemma ma:AnalyticAt ℂ (fun t=>mom ah (line t) 0) 0:=by
 have ij:AnalyticAt ℂ (fun t=>Iflux ah (line t) 0) 0:=((Kernel.J ah kfreq).analyticAt _).comp (pAna.fun_mul Hanalytic)
 have e:=((show AnalyticAt ℂ (fun _:ℂ=>(Core.P a 0:ℂ)) 0 from analyticAt_const).fun_mul za).fun_sub
    (ij.fun_div (show AnalyticAt ℂ (fun _:ℂ=>(Core.mode a 0:ℂ)) 0 from analyticAt_const) (nseed a 0))
 apply e.congr;exact Eventually.of_forall fun t=>by simp [mom,R]
lemma kvalA:AnalyticAt ℂ kval 0:=by rw[show kval=fun t=> -(12/5:ℂ)+5/12*t^2 from funext Kform];exact analyticAt_const.fun_add (analyticAt_const.fun_mul (analyticAt_id.pow 2))
lemma coA:AnalyticAt ℂ co 0:=by rw[show co=fun t=>12/5+t from funext cform];exact analyticAt_const.fun_add analyticAt_id
lemma LA:AnalyticAt ℂ (fun t=>L ah (line t)) 0:=by
 have av:AnalyticAt ℂ (fun t=>Mode.average (rad ah (line t))) 0:=(Kernel.avgCLM.analyticAt _).comp ((show AnalyticAt ℂ (fun _:ℂ=>seed ah) 0 from analyticAt_const).fun_mul Hanalytic)
 exact (kvalA.fun_mul ya).fun_add ((analyticAt_const.fun_mul coA).fun_mul av)
lemma MA:AnalyticAt ℂ (fun t=>M ah (line t)) 0:=(kvalA.fun_mul ma).fun_sub (coA.fun_mul ya)
theorem values:L ah (line 0)=(L0 a:ℂ) ∧ M ah (line 0)=(M0 a:ℂ):=by
 have e:=lc.continuousAt (x:=0) |>.tendsto;rw[line0] at e
 exact ⟨tendsto_nhds_unique LA.continuousAt.tendsto ((LM ah).1.comp e),tendsto_nhds_unique MA.continuousAt.tendsto ((LM ah).2.comp e)⟩
end AdS4CFT3.Planar.Hor.RN.Exceptional.Fixed
