import AdS4CFT3.HydroBoost
/-! # Exact integrated Ward/Wronskian identity for the physical shear source
The endpoint determinant is reduced to three ordinary finite radial moments.
At the exact boost seed the first frequency and momentum derivatives are
therefore obtained without differentiating a formal perturbation ansatz. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro
open Hor.RN.Mode (U)
def mom{a:ℝ}(ha:a<3)(n:ℕ)(p:E):ℂ:=Hor.RN.Kernel.avgCLM (U^n*Y ha p)
def src{a:ℝ}(ha:a<3)(p:E):ℂ:=DC.lift (Y ha p) 0
def derivUV{a:ℝ}(ha:a<3)(p:E):ℂ:=DC.lift (P ha p) 0
lemma momA{a:ℝ}(ha:a<3)(n:ℕ):AnalyticAt ℂ (mom ha n) 0:=
 (Hor.RN.Kernel.avgCLM.analyticAt _).comp (analyticAt_const.fun_mul (regular_solution_analytic ha).1)
lemma srcA{a:ℝ}(ha:a<3):AnalyticAt ℂ (src ha) 0:=
 ((ContinuousMap.evalCLM ℂ (DC.clip 0):X→L[ℂ]ℂ).analyticAt _).comp (regular_solution_analytic ha).1
lemma derivUVA{a:ℝ}(ha:a<3):AnalyticAt ℂ (derivUV ha) 0:=
 ((ContinuousMap.evalCLM ℂ (DC.clip 0):X→L[ℂ]ℂ).analyticAt _).comp (regular_solution_analytic ha).2
lemma src0{a:ℝ}(ha:a<3):src ha 0=0:=by unfold src;rw[(boosted_mode ha).2];change ((DC.clip 0:ℝ):ℂ)=0;rw[DC.clip_val (by norm_num)];norm_num
lemma derivUV0{a:ℝ}(ha:a<3):derivUV ha 0=1:=by unfold derivUV;rw[(boosted_mode ha).1];rfl
lemma mom0{a:ℝ}(ha:a<3)(n:ℕ):mom ha n 0=1/((n:ℂ)+2):=by
 unfold mom;rw[(boosted_mode ha).2]
 change (∫u in (0:ℝ)..1,DC.lift (U^n*U) u)=_
 calc _=∫u in (0:ℝ)..1,((u^(n+1):ℝ):ℂ):=by
        apply intervalIntegral.integral_congr;intro u h;rw[uIcc_of_le zero_le_one] at h
        change ((DC.clip u:ℝ):ℂ)^n*((DC.clip u:ℝ):ℂ)=_;rw[DC.clip_val h];change (u:ℂ)^n*(u:ℂ)=((u^(n+1):ℝ):ℂ);rw[pow_succ];push_cast;rfl
      _=_:=by rw[intervalIntegral.integral_ofReal,integral_pow];push_cast;norm_num;ring
def wr{a:ℝ}(ha:a<3)(p:E)(u:ℝ):=(u:ℂ)*flux ha p u-(f a u:ℂ)*fld ha p u-2*p.2*(u:ℂ)*fld ha p u
def wrR{a:ℝ}(ha:a<3)(p:E):X:=(-2*p.2) • (U^0*Y ha p)+K a p.1 • (U^1*Y ha p)-p.1 • (U^2*Y ha p)
lemma wrD{a u:ℝ}(ha:a<3){p:E}(h:IsUnit (S ha p))(hu:u∈Icc (0:ℝ) 1):
 HasDerivAt (wr ha p) (DC.lift (wrR ha p) u) u:=by
 obtain ⟨yd,fu,fd⟩:=charged_shear_equation ha h hu
 have idc:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
 apply ((((idc.fun_mul fd).fun_sub ((fD a u).ofReal_comp.fun_mul yd)).fun_sub ((idc.const_mul (2*p.2)).fun_mul yd))).congr_deriv
 rw[←fu]
 change _=(-2*p.2)*(DC.lift U u^0*DC.lift (Y ha p) u)+K a p.1*(DC.lift U u^1*DC.lift (Y ha p) u)-p.1*(DC.lift U u^2*DC.lift (Y ha p) u)
 have ex:DC.lift U u=(u:ℂ):=by change ((DC.clip u:ℝ):ℂ)=_;rw[DC.clip_val hu]
 rw[ex,fld_eq ha p hu];unfold fp mix c0;push_cast;ring
lemma endpoints{a:ℝ}(ha:a<3)(p:E):wr ha p 1= -2*p.2 ∧ wr ha p 0= -src ha p:=by
 have z:=fld_eq ha p (u:=0) (by norm_num)
 simp[wr,(horizon_regular ha p).1,(horizon_regular ha p).2.1,←z,src]
theorem exact_evans{a:ℝ}(ha:a<3){p:E}(h:IsUnit (S ha p)):
 src ha p=2*p.2*(1-mom ha 0 p)+K a p.1*mom ha 1 p-p.1*mom ha 2 p:=by
 have i:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
   (fun u hu=>wrD ha h (by simpa only[uIcc_of_le zero_le_one] using hu)) ((DC.liftC (wrR ha p)).intervalIntegrable ..)
 change Hor.RN.Kernel.avgCLM (wrR ha p)=wr ha p 1-wr ha p 0 at i
 unfold wrR at i;rw[map_sub,map_add,map_smul,map_smul,map_smul,(endpoints ha p).1,(endpoints ha p).2] at i
 change (-2*p.2)*mom ha 0 p+K a p.1*mom ha 1 p-p.1*mom ha 2 p= -2*p.2-(-src ha p) at i
 linear_combination -i
end AdS4CFT3.Planar.Hydro
