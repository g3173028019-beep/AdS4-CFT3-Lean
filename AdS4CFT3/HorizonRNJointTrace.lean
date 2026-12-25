import AdS4CFT3.HorizonRNJointGreen
import AdS4CFT3.HorizonRNBoundarySkipping
/-! # Joint charged boundary jets before projection onto the KI sheets
All of the actual odd-field traces are holomorphic in independent complex K,c,s.
The physical response and source in (sheet parameter, offset frequency) are
then holomorphic, including at the colliding eigenvalues. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Jet
open Mode Angular Skipping JointGreen
def dz(a:ℝ)(p:Pm):=p.2.2-(kr a:ℂ)
lemma dz0(a:ℝ):dz a (Mode.star a)=0:=by simp[dz,Mode.star,kE]
lemma plusdz(a:ℝ)(p:Pm):(kr a:ℂ)+dz a p=p.2.2:=by unfold dz;ring
lemma fa{p:Pm}:AnalyticAt ℂ (fun q:Pm=>q.2.2) p:=analyticAt_snd.comp (f:=Prod.snd) analyticAt_snd
lemma ca{p:Pm}:AnalyticAt ℂ (fun q:Pm=>q.2.1) p:=analyticAt_fst.comp (f:=Prod.snd) analyticAt_snd
lemma dza(a:ℝ){p:Pm}:AnalyticAt ℂ (dz a) p:=fa.fun_sub analyticAt_const
lemma wA{a:ℝ}(ha:a<3){p:Pm}:AnalyticAt ℂ (W ha) p:=by
 unfold W
 exact analyticAt_const.fun_mul ((((analyticAt_fst.fun_add analyticAt_const).fun_smul analyticAt_const).fun_sub
   ((ca.fun_sub analyticAt_const).fun_smul analyticAt_const)).fun_add
   ((analyticAt_const.fun_mul (fa.fun_sub analyticAt_const)).fun_smul analyticAt_const))
theorem solA{a:ℝ}(ha:a<3):AnalyticAt ℂ (sol ha) (Mode.star a):=by
 have e:=fieldA ha (krP ha) (invSeed ha) (dza a) (dz0 a) (wA ha) (w0 ha)
 change AnalyticAt ℂ (fun t:Pm=>Kernel.H a t.2.2 (invSeed ha) (W ha t)) (Mode.star a)
 simpa only[plusdz] using e
lemma zA{a:ℝ}(ha:a<3):AnalyticAt ℂ (fun p=>z ha p 0) (Mode.star a):=by
 have e:=((ContinuousMap.evalCLM ℂ (DC.clip 0):Kernel.X→L[ℂ]ℂ).analyticAt _).comp (solA ha)
 apply e.congr;filter_upwards[neighborhood ha] with p h using z_eq ha h (by norm_num)
lemma yA{a:ℝ}(ha:a<3):AnalyticAt ℂ (fun p=>fld ha p 0) (Mode.star a):=analyticAt_const.fun_mul (zA ha)
lemma jA{a:ℝ}(ha:a<3):AnalyticAt ℂ (fun p=>Iflux ha p 0) (Mode.star a):=by
 have e:=fluxA ha (krP ha) (dza a) (dz0 a) ((wA ha).fun_mul (solA ha))
 simpa only[plusdz,Iflux] using e
lemma pA{a:ℝ}(ha:a<3):AnalyticAt ℂ (fun p=>mom ha p 0) (Mode.star a):=by
 have e:=((show AnalyticAt ℂ (fun _:Pm=>(Core.P a 0:ℂ)) (Mode.star a) from analyticAt_const).fun_mul (zA ha)).fun_sub
    ((jA ha).fun_div (show AnalyticAt ℂ (fun _:Pm=>(Core.mode a 0:ℂ)) (Mode.star a) from analyticAt_const) (nseed a 0))
 apply e.congr;exact Eventually.of_forall fun t=>by simp [mom,R]
theorem Lanalytic{a:ℝ}(ha:a<3):AnalyticAt ℂ (L ha) (Mode.star a):=by
 have av:AnalyticAt ℂ (fun t=>Mode.average (rad ha t)) (Mode.star a):=(Kernel.avgCLM.analyticAt _).comp ((show AnalyticAt ℂ (fun _:Pm=>seed ha) (Mode.star a) from analyticAt_const).fun_mul (solA ha))
 exact (analyticAt_fst.fun_mul (yA ha)).fun_add ((analyticAt_const.fun_mul ca).fun_mul av)
theorem Manalytic{a:ℝ}(ha:a<3):AnalyticAt ℂ (M ha) (Mode.star a):=(analyticAt_fst.fun_mul (pA ha)).fun_sub (ca.fun_mul (yA ha))
lemma valL{a:ℝ}(ha:a<3):L ha (Mode.star a)=(L0 a:ℂ):=tendsto_nhds_unique (Lanalytic ha).continuousAt.tendsto (LM ha).1
lemma valM{a:ℝ}(ha:a<3):M ha (Mode.star a)=(M0 a:ℂ):=tendsto_nhds_unique (Manalytic ha).continuousAt.tendsto (LM ha).2
abbrev E:=ℂ × ℂ
def par2(a:ℝ)(p:E):=par a p.1 p.2
@[simp] lemma par0{a:ℝ}(ha:a<3):par2 a 0=Mode.star a:=by change (Cover.K a 0,Cover.coef a 0,Cover.b a 0+0)=Mode.star a;rw[zeroK,zeroc,zerob ha,add_zero];rfl
lemma ka(a:ℝ){p:E}:AnalyticAt ℂ (fun q:E=>Cover.K a q.1) p:=by
 unfold Cover.K;simp only[div_eq_mul_inv];exact analyticAt_const.fun_add (((analyticAt_const.fun_mul analyticAt_fst).fun_add (analyticAt_fst.pow 2)).fun_mul analyticAt_const)
lemma coa(a:ℝ){p:E}:AnalyticAt ℂ (fun q:E=>Cover.coef a q.1) p:=analyticAt_const.fun_add analyticAt_fst
lemma ba{a:ℝ}(ha:a<3):AnalyticAt ℂ (fun q:E=>Cover.b a q.1) 0:=by
 have nz:2*Cover.coef (a:ℂ) 0≠0:=by rw[zeroc];exact mul_ne_zero (by norm_num) (cpos ha)
 exact ((ka a).pow 2).fun_div (analyticAt_const.fun_mul (coa a)) nz
lemma pa{a:ℝ}(ha:a<3):AnalyticAt ℂ (par2 a) 0:=(ka a).prod ((coa a).prod ((ba ha).fun_add analyticAt_snd))
lemma frequencyA{a:ℝ}(ha:a<3):AnalyticAt ℂ (fun q:E=>Cover.b a q.1+q.2) 0:=(ba ha).fun_add analyticAt_snd
theorem trace_analytic{a:ℝ}(h0:0<a)(ha:a<3):
 AnalyticAt ℂ (fun p:E=>numer ha p.1 p.2) 0 ∧ AnalyticAt ℂ (fun p:E=>src ha p.1 p.2) 0:=by
 have la:AnalyticAt ℂ (fun p:E=>L ha (par2 a p)) 0:=by
   have e:AnalyticAt ℂ (Mode.L ha) (par2 a 0):=par0 ha ▸ Lanalytic ha
   exact e.comp (pa ha)
 have ma:AnalyticAt ℂ (fun p:E=>M ha (par2 a p)) 0:=by
   have e:AnalyticAt ℂ (Mode.M ha) (par2 a 0):=par0 ha ▸ Manalytic ha
   exact e.comp (pa ha)
 have H:∀ᶠp in 𝓝 (0:E),ok ha (par2 a p) ∧ Cover.coef (a:ℂ) p.1≠0:=by
   have q:=(pa ha).continuousAt.tendsto;rw[par0 ha] at q
   exact (q.eventually (neighborhood ha)).and ((coa a (p:=0)).continuousAt.tendsto.eventually_ne (by change Cover.coef (a:ℂ) 0≠0;rw[zeroc];exact cpos ha))
 have na:AnalyticAt ℂ (fun p:E=>numer ha p.1 p.2) 0:=by
   have g:=((analyticAt_const (v:=(-2:ℂ))).fun_mul (frequencyA ha) |>.fun_mul ((ka a).fun_add (coa a))).fun_add (analyticAt_snd.fun_mul la)
   apply g.congr;filter_upwards[H] with p hp
   have e:=trace ha hp.1 (Cover.spectral (Complex.ofReal_ne_zero.mpr h0.ne') p.1 hp.2)
   unfold par2 at e;unfold numer;rw[e.1];dsimp only[par2,par];ring
 have ga:AnalyticAt ℂ (fun p:E=>grad ha p.1 p.2) 0:=by
   apply (analyticAt_snd.fun_mul ma).congr;filter_upwards[H] with p hp
   have e:=trace ha hp.1 (Cover.spectral (Complex.ofReal_ne_zero.mpr h0.ne') p.1 hp.2)
   unfold par2 at e;unfold grad;rw[e.2];dsimp only[par2,par];ring
 exact ⟨na,ga.fun_sub ((frequencyA ha).fun_mul na)⟩
end AdS4CFT3.Planar.Hor.RN.Jet

