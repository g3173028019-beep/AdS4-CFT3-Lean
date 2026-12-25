import AdS4CFT3.HydroDiffusionPole
/-! # True profile variations on the charged source-free curve -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Variation
open Hor.RN.Mode (U)
def cutL(u:ℝ):X→ₗ[ℂ]ℂ where
 toFun W:=∫v in (0:ℝ)..u,DC.lift W v
 map_add' W Z:=by rw[←intervalIntegral.integral_add ((DC.liftC W).intervalIntegrable ..) ((DC.liftC Z).intervalIntegrable ..)];rfl
 map_smul' c W:=by change _=c*_;rw[←intervalIntegral.integral_const_mul];rfl
def cut(u:ℝ):X→L[ℂ]ℂ:=(cutL u).mkContinuous |u| (fun W=>by
 have e:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=u) (C:=‖W‖) (f:=DC.lift W) (fun v _=>DC.lift_bound W v)
 change ‖∫v in (0:ℝ)..u,DC.lift W v‖≤ |u| * ‖W‖;simpa only[sub_zero,mul_comm] using e)
lemma cutPrim(W:X)(u:ℝ):prim W u=cut 1 W-cut u W:=by
 have e:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) ((DC.liftC W).intervalIntegrable (0:ℝ) u) ((DC.liftC W).intervalIntegrable u 1)
 change _=(∫v in (0:ℝ)..1,DC.lift W v)-(∫v in (0:ℝ)..u,DC.lift W v)
 rw[←e];unfold prim;abel
lemma cutU(n:ℕ){u:ℝ}(hu:u∈Icc (0:ℝ) 1):cut u (U^n*U)=(u:ℂ)^(n+2)/((n:ℂ)+2):=by
 change (∫v in (0:ℝ)..u,DC.lift (U^n*U) v)=_
 calc _=∫v in (0:ℝ)..u,((v^(n+1):ℝ):ℂ):=by
        apply intervalIntegral.integral_congr;intro v b;rw[uIcc_of_le hu.1] at b
        change ((DC.clip v:ℝ):ℂ)^n*((DC.clip v:ℝ):ℂ)=((v^(n+1):ℝ):ℂ)
        rw[DC.clip_val ⟨b.1,b.2.trans hu.2⟩,pow_succ];push_cast;rfl
      _=_:=by rw[intervalIntegral.integral_ofReal,integral_pow];push_cast;norm_num;ring
def Yb{a:ℝ}(h:0<a)(ha:a<3)(x:ℂ):=Y ha (curve h ha x)
def Pb{a:ℝ}(h:0<a)(ha:a<3)(x:ℂ):=P ha (curve h ha x)
def Y1{a:ℝ}(h:0<a)(ha:a<3):X:=deriv (Yb h ha) 0
def P1{a:ℝ}(h:0<a)(ha:a<3):X:=deriv (Pb h ha) 0
lemma YbA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (Yb h ha) 0:=by
 have e:AnalyticAt ℂ (Y ha) (curve h ha 0):=curve0 h ha ▸ (regular_solution_analytic ha).1
 exact e.comp (curveA h ha)
lemma PbA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (Pb h ha) 0:=by
 have e:AnalyticAt ℂ (P ha) (curve h ha 0):=curve0 h ha ▸ (regular_solution_analytic ha).2
 exact e.comp (curveA h ha)
lemma y10{a:ℝ}(h:0<a)(ha:a<3):HasDerivAt (Yb h ha) (Y1 h ha) 0:=(YbA h ha).differentiableAt.hasDerivAt
lemma p10{a:ℝ}(h:0<a)(ha:a<3):HasDerivAt (Pb h ha) (P1 h ha) 0:=(PbA h ha).differentiableAt.hasDerivAt
lemma yb0{a:ℝ}(h:0<a)(ha:a<3):Yb h ha 0=U:=by unfold Yb;rw[curve0,(boosted_mode ha).2]
lemma pb0{a:ℝ}(h:0<a)(ha:a<3):Pb h ha 0=1:=by unfold Pb;rw[curve0,(boosted_mode ha).1]
def tt{a:ℝ}(h:0<a)(ha:a<3)(x:ℂ):=(curve h ha x).1
def t1(a:ℝ):ℂ:=1/k0 a
lemma inverseslope{a:ℝ}(h:0<a)(ha:a<3):HasDerivAt (tt h ha) (t1 a) 0:=by
 have bd:HasStrictFDerivAt (back h ha) ((iso h).symm:E→L[ℂ]E) 0:=by rw[←F0 ha];exact (nonsing h ha).to_localInverse
 have dw:HasDerivAt (fun w:ℂ=>(w,(0:ℂ))) (1,0) 0:=(hasDerivAt_id' _).prodMk (hasDerivAt_const _ (0:ℂ))
 have inv:(iso h).symm ((1,0):E)=undo a (1,0):=by apply (iso h).injective;rw[(iso h).apply_symm_apply];exact (jr h _).symm
 have d:HasDerivAt (curve h ha) (undo a (1,0)) 0:=(bd.hasFDerivAt.comp_hasDerivAt (f:=fun w:ℂ=>(w,(0:ℂ))) 0 dw).congr_deriv inv
 exact fstL.hasFDerivAt.comp_hasDerivAt (f:=curve h ha) 0 d
def val(u:ℝ):X→L[ℂ]ℂ:=ContinuousMap.evalCLM ℂ (DC.clip u)
lemma yD{a:ℝ}(h:0<a)(ha:a<3)(u:ℝ):HasDerivAt (fun x=>DC.lift (Yb h ha x) u) (DC.lift (Y1 h ha) u) 0:=(val u).hasFDerivAt.comp_hasDerivAt (f:=Yb h ha) 0 (y10 h ha)
lemma pD{a:ℝ}(h:0<a)(ha:a<3)(u:ℝ):HasDerivAt (fun x=>DC.lift (Pb h ha x) u) (DC.lift (P1 h ha) u) 0:=(val u).hasFDerivAt.comp_hasDerivAt (f:=Pb h ha) 0 (p10 h ha)
lemma fy{a u:ℝ}(h:0<a)(ha:a<3)(hu:u∈Icc (0:ℝ) 1):DC.lift (Y1 h ha) u= -prim (P1 h ha) u:=by
 have d{v:ℝ}:HasDerivAt (fun x=>cut v (Pb h ha x)) (cut v (P1 h ha)) 0:=(cut v).hasFDerivAt.comp_hasDerivAt (f:=Pb h ha) 0 (p10 h ha)
 have s:=((hasDerivAt_const (0:ℂ) (1:ℂ)).fun_sub ((d (v:=1)).fun_sub (d (v:=u))))
 have eq:HasDerivAt (fun x=>DC.lift (Yb h ha x) u) (0-(cut 1 (P1 h ha)-cut u (P1 h ha))) 0:=by
   apply s.congr_of_eventuallyEq;exact Eventually.of_forall (fun x=>by dsimp only;unfold Yb;rw[fld_eq ha _ hu];unfold fld;rw[cutPrim];rfl)
 rw[cutPrim];simpa only[zero_sub] using (yD h ha u).unique eq
def cm{a:ℝ}(h:0<a)(ha:a<3)(u:ℝ)(n:ℕ)(x:ℂ):=cut u (U^n*Yb h ha x)
lemma cmA{a:ℝ}(h:0<a)(ha:a<3)(u:ℝ)(n:ℕ):AnalyticAt ℂ (cm h ha u n) 0:=
 ((cut u).analyticAt _).comp (analyticAt_const.fun_mul (YbA h ha))
lemma cm0{a u:ℝ}(h:0<a)(ha:a<3)(hu:u∈Icc (0:ℝ) 1)(n:ℕ):cm h ha u n 0=(u:ℂ)^(n+2)/((n:ℂ)+2):=by unfold cm;rw[yb0,cutU n hu]
theorem finite_radius{a u:ℝ}(h:0<a)(ha:a<3)(hu:u∈Icc (0:ℝ) 1):∀ᶠx:ℂ in 𝓝 0,
 (u:ℂ)*(f a u:ℂ)*DC.lift (Pb h ha x) u-(f a u:ℂ)*DC.lift (Yb h ha x) u-2*rate h ha x*(u:ℂ)*DC.lift (Yb h ha x) u=
 -2*rate h ha x*cm h ha u 0 x+x*cm h ha u 1 x-tt h ha x*cm h ha u 2 x:=by
 filter_upwards[true_pole h ha] with x ok
 let p:=curve h ha x
 have ex:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=u) (fun t ht=>wrD ha ok.2.2.1 (by rw[uIcc_of_le hu.1] at ht;exact ⟨ht.1,ht.2.trans hu.2⟩)) ((DC.liftC (wrR ha p)).intervalIntegrable ..)
 change cut u (wrR ha p)=wr ha p u-wr ha p 0 at ex
 rw[(endpoints ha p).2,show src ha p=0 from ok.2.1,neg_zero,sub_zero] at ex
 unfold wrR at ex;rw[map_sub,map_add,map_smul,map_smul,map_smul] at ex
 change (-2*p.2)*cm h ha u 0 x+K a p.1*cm h ha u 1 x-p.1*cm h ha u 2 x=wr ha p u at ex
 rw[show K a p.1=x from ok.1] at ex
 unfold wr at ex;rw[←flux_eq ha ok.2.2.1 hu,←fld_eq ha p hu] at ex
 change _=(-2*p.2)*cm h ha u 0 x+x*cm h ha u 1 x-p.1*cm h ha u 2 x
 rw[ex];change (u:ℂ)*(f a u:ℂ)*DC.lift (P ha p) u-(f a u:ℂ)*DC.lift (Y ha p) u-2*p.2*(u:ℂ)*DC.lift (Y ha p) u=
  (u:ℂ)*((f a u:ℂ)*DC.lift (P ha p) u)-(f a u:ℂ)*DC.lift (Y ha p) u-2*p.2*(u:ℂ)*DC.lift (Y ha p) u
 ring
end AdS4CFT3.Planar.Hydro.Variation
