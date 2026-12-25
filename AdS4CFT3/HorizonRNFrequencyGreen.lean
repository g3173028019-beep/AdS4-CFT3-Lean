import AdS4CFT3.HorizonRNLagMoments
/-! # Full complex-frequency holomorphy, in operator norm
The resummed charged-horizon moments are proved to equal both original
Volterra operators, not merely formal coefficient sequences. -/
noncomputable section
set_option maxHeartbeats 700000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.RN.Moments
open Kernel
def total(a:ℝ)(s:ℂ)(D Y:X)(v r:ℝ):=wt a D v*ex s (ComplexMode.lag a v r)*DC.lift Y (ComplexMode.ray v r)
lemma point_sum{σ:ℝ}(hs:0<σ)(a:ℝ)(z:ℂ)(D Y:X)(v r:ℝ):
 HasSum (fun n:ℕ=>(z/(σ:ℂ))^n*ker a σ D n Y v r) (total a ((σ:ℂ)+z) D Y v r):=by
 let L:ℂ:=ComplexMode.lag a v r
 have nz:(σ:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hs.ne'
 let E:ℂ:=Complex.exp (-2*(σ:ℂ)*L)
 let P:ℂ:= -2*z*L
 have eq:z/(σ:ℂ)*(-(scale a σ v r:ℂ))=P:=by unfold P L scale;push_cast;field_simp[nz] <;> ring
 have q:=((NormedSpace.expSeries_div_hasSum_exp P).mul_left (wt a D v*E)).mul_right (DC.lift Y (ComplexMode.ray v r))
 rw[←Complex.exp_eq_exp_ℂ] at q
 have sq:(fun n:ℕ=>(z/(σ:ℂ))^n*ker a σ D n Y v r)=(fun n:ℕ=>(wt a D v*E)*(P^n/(n.factorial:ℂ))*DC.lift Y (ComplexMode.ray v r)):=by
   funext n;unfold ker m;push_cast
   rw[←eq,mul_pow];dsimp only[E,L];unfold scale;push_cast;ring_nf
 have st:wt a D v*E*Complex.exp P*DC.lift Y (ComplexMode.ray v r)=total a ((σ:ℂ)+z) D Y v r:=by
   unfold total ex E P L
   rw[mul_assoc (wt ..) _ (Complex.exp _),←Complex.exp_add];congr 3;ring
 rw[sq,←st];exact q
lemma inn_sum{a σ:ℝ}(ha:a<3)(hs:0<σ){z:ℂ}(hw:‖z/(σ:ℂ)‖≤1/2)(D Y:X)(v:ℝ):
 HasSum (fun n:ℕ=>(z/(σ:ℂ))^n*inn a σ D n Y v) (∫r in (0:ℝ)..1,total a ((σ:ℂ)+z) D Y v r):=by
 unfold inn
 apply ComplexMode.geometric_interchange (u:=(0:ℝ)) (v:=(1:ℝ)) (z:=z/(σ:ℂ)) (F:=total a ((σ:ℂ)+z) D Y v) zero_le_one hw (T:=fun n=>ker a σ D n Y v) (g:=fun _=>cost a D*‖Y‖) _ intervalIntegrable_const (fun n r _=>kerB ha hs D n Y v r) (fun r _=>point_sum hs a z D Y v r)
 intro n;have cm:Measurable (fun r:ℝ=>(v,r)):=measurable_const.prodMk measurable_id
 simpa only [Function.comp_def] using (kerM ha σ D n Y).comp cm
lemma inn_true{a v:ℝ}(s:ℂ)(D Y:X)(hv:v∈Icc (0:ℝ) 1):
 (∫r in (0:ℝ)..1,total a s D Y v r)=q a s D Y v:=by
 rw[q_eq s D Y hv];rcases hv.2.eq_or_lt with ev|ltv
 · subst v;simp[total,wt,Planar.f1]
 · have hh:v∈Ico (0:ℝ) 1:=⟨hv.1,ltv⟩
   have ep:(∫r in (0:ℝ)..1,total a s D Y v r)=wt a D v*Kernel.up a s v*(∫r in (0:ℝ)..1,Kernel.g a s Y (ComplexMode.ray v r)):=by
     rw[←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr_ae;apply ae_of_all
     intro r hr;rw[uIoc_of_le zero_le_one] at hr
     have b:=ComplexMode.ray_range hh hr;have hh':ComplexMode.ray v r∈Ico (0:ℝ) 1:=⟨hv.1.trans b.1,b.2⟩
     unfold total Kernel.g;rw[ComplexMode.lag,if_pos ⟨hh,hr⟩,ComplexMode.ext,if_pos hh',ComplexMode.ext,if_pos hh]
     rw[atom,if_neg b.2.ne,←Kernel.prod a s (DC.depth a (ComplexMode.ray v r)) v]
     ring
   rw[ep,wt,if_pos hh,Kernel.flux,Kernel.tail,←ComplexMode.affine_change v (Kernel.g a s Y),fac]
   push_cast
   have e:(1:ℂ)-(v:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr ltv).ne'
   field_simp[e] <;> ring
lemma out_sum{a σ u:ℝ}(ha:a<3)(hs:0<σ){z:ℂ}(hw:‖z/(σ:ℂ)‖≤1/2)(D Y:X)(hu:u∈Icc (0:ℝ) 1):
 HasSum (fun n:ℕ=>(z/(σ:ℂ))^n*out a σ D n Y u) (V a ((σ:ℂ)+z) D Y u):=by
 apply ComplexMode.geometric_interchange hu.2 hw (fun n=>innM ha σ D n Y) (g:=fun _=>cost a D*‖Y‖) intervalIntegrable_const (fun n v _=>innB ha hs D n Y v)
 intro v hv;rw[←inn_true _ _ _ (show v∈Icc (0:ℝ) 1 from ⟨hu.1.trans hv.1.le,hv.2⟩)];exact inn_sum ha hs hw D Y v
def OH{a σ:ℝ}(ha:a<3)(hs:0<σ)(D:X):ℂ→(X→L[ℂ]X):=ComplexMode.series σ (Om ha hs D)
def JH{a σ:ℝ}(ha:a<3)(hs:0<σ):ℂ→(X→L[ℂ]ℂ):=ComplexMode.series σ (Jm ha hs)
lemma Oanalytic{a σ:ℝ}(ha:a<3)(hs:0<σ)(D:X):AnalyticAt ℂ (OH ha hs D) 0:=
 (ComplexMode.operator_holomorphic hs (OmB ha hs D)).analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
lemma Janalytic{a σ:ℝ}(ha:a<3)(hs:0<σ):AnalyticAt ℂ (JH ha hs) 0:=
 (ComplexMode.operator_holomorphic hs (JmB ha hs)).analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
lemma ratioB{σ:ℝ}(hs:0<σ){z:ℂ}(w:‖z‖≤σ/2):‖z/(σ:ℂ)‖≤1/2:=by
 rw[norm_div,Complex.norm_real,Real.norm_of_nonneg hs.le];apply (div_le_iff₀ hs).mpr;linarith
lemma posfreq{σ:ℝ}(hs:0<σ){z:ℂ}(w:‖z‖≤σ/2):0≤((σ:ℂ)+z).re:=by
 have b:=(abs_le.mp (Complex.abs_re_le_norm z)).1;simp only[Complex.add_re,Complex.ofReal_re];linarith
theorem trueOp{a σ:ℝ}(ha:a<3)(hs:0<σ)(D:X){z:ℂ}(w:‖z‖≤σ/2):
 OH ha hs D z=Kernel.op ha (posfreq hs w) D:=by
 ext Y u
 have S:=ComplexMode.series_sum (E:=ComplexMode.EndRad) (M:=Om ha hs D) (G:=cost a D) hs (OmB ha hs D) w
 have e:=(ContinuousMap.evalCLM ℂ u:X→L[ℂ]ℂ).hasSum ((ContinuousLinearMap.apply ℂ X Y).hasSum S)
 have em(n:ℕ):Om ha hs D n Y u=out a σ D n Y u:=rfl
 have q:HasSum (fun n:ℕ=>(z/(σ:ℂ))^n*out a σ D n Y u) (OH ha hs D z Y u):=by simpa only [OH,map_smul,ContinuousLinearMap.apply_apply,ContinuousMap.evalCLM_apply,smul_eq_mul,em] using e
 exact q.unique (out_sum ha hs (ratioB hs w) D Y u.property)
theorem trueJ{a σ:ℝ}(ha:a<3)(hs:0<σ){z:ℂ}(w:‖z‖≤σ/2):
 JH ha hs z=Kernel.J ha (posfreq hs w):=by
 ext Y
 have S:=ComplexMode.series_sum (E:=ComplexMode.EndFlux) (M:=Jm ha hs) (G:=cost a 1) hs (JmB ha hs) w
 have em(n:ℕ):Jm ha hs n Y=inn a σ 1 n Y 0:=rfl
 have e:HasSum (fun n:ℕ=>(z/(σ:ℂ))^n*inn a σ 1 n Y 0) (JH ha hs z Y):=by simpa only [JH,map_smul,ContinuousLinearMap.apply_apply,smul_eq_mul,em] using (ContinuousLinearMap.apply ℂ ℂ Y).hasSum S
 have h:=inn_sum ha hs (ratioB hs w) 1 Y 0
 rw[inn_true _ _ _ (by norm_num : (0:ℝ)∈Icc 0 1),q_eq _ _ _ (by norm_num)] at h
 have q:DC.lift (1:X) 0=1:=rfl
 rw[q,Planar.f0] at h;simp only[one_mul,Complex.ofReal_one,div_one] at h
 exact e.unique h
end AdS4CFT3.Planar.Hor.RN.Moments

