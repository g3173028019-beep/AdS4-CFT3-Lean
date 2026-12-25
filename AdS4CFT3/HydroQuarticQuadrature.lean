import AdS4CFT3.HydroRadialCorrection
import AdS4CFT3.HydroQuarticCoefficient
/-! # A real one-dimensional quartic coefficient for the true charged pole -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Variation
open Hor.RN.Mode (U)
def crop(a u:ℝ):=denc a (DC.clip u)
def tip(a u:ℝ):=∫v in u..1,crop a v
lemma cropC{a:ℝ}(h:0<a)(ha:a<3):Continuous (crop a):=(continuousOn_iff_continuous_restrict.mp (dCont h ha)).comp DC.clipC
lemma cropEq{a u:ℝ}(hu:u∈Icc (0:ℝ) 1):crop a u=denc a u:=by unfold crop;rw[DC.clip_val hu]
lemma tipEq{a u:ℝ}(hu:u∈Icc (0:ℝ) 1):tip a u=tailDens a u:=by
 unfold tip tailDens;apply intervalIntegral.integral_congr;intro v hv;rw[uIcc_of_le hu.2] at hv;exact cropEq ⟨hu.1.trans hv.1,hv.2⟩
lemma tipD{a:ℝ}(h:0<a)(ha:a<3)(u:ℝ):HasDerivAt (tip a) (-crop a u) u:=intervalIntegral.integral_hasDerivAt_left ((cropC h ha).intervalIntegrable ..) (cropC h ha).stronglyMeasurable.stronglyMeasurableAtFilter (cropC h ha).continuousAt
lemma yzero{a:ℝ}(h:0<a)(ha:a<3):DC.lift (Y1 h ha) 0=0:=by
 have d:HasDerivAt (fun x=>DC.lift (Yb h ha x) 0) 0 0:=(hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq ((true_pole h ha).mono (fun x ok=>ok.2.1))
 exact (yD h ha 0).unique d
lemma profile1{a u:ℝ}(h:0<a)(ha:a<3)(hu:u∈Icc (0:ℝ) 1):DC.lift (Y1 h ha) u= -(u:ℂ)*(tip a u:ℂ):=by
 rcases eq_or_lt_of_le hu.1 with z|z
 · subst u;rw[yzero];simp
 · rw[tipEq hu];exact explicit_variation h ha ⟨z,hu.2⟩
def mon(n:ℕ)(u:ℝ):=u^(n+2)/((n:ℝ)+2)
lemma monD(n:ℕ)(u:ℝ):HasDerivAt (mon n) (u^(n+1)) u:=by
 apply (((hasDerivAt_id' u).fun_pow (n+2)).div_const ((n:ℝ)+2)).congr_deriv
 push_cast;field_simp
def integralMoment(a:ℝ)(n:ℕ):=∫u in (0:ℝ)..1,mon n u*crop a u
theorem explicit_moment{a:ℝ}(h:0<a)(ha:a<3)(n:ℕ):M1 h ha n= -(integralMoment a n:ℂ):=by
 have tC:Continuous (tip a):=continuous_iff_continuousAt.mpr (fun u=>(tipD h ha u).continuousAt)
 have mC:Continuous (mon n):=continuous_iff_continuousAt.mpr (fun u=>(monD n u).continuousAt)
 have A:Continuous (fun u:ℝ=>u^(n+1)*tip a u):=(continuous_id.pow _).mul tC
 have B:Continuous (fun u:ℝ=>mon n u*crop a u):=mC.mul (cropC h ha)
 have pr(u:ℝ):HasDerivAt (fun v=>mon n v*tip a v) (u^(n+1)*tip a u-mon n u*crop a u) u:=by
   apply ((monD n u).fun_mul (tipD h ha u)).congr_deriv;ring
 have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun u _=>pr u) ((A.sub B).intervalIntegrable ..)
 rw[intervalIntegral.integral_sub (A.intervalIntegrable ..) (B.intervalIntegrable ..)] at e
 have e0:mon n 1*tip a 1-mon n 0*tip a 0=0:=by simp[tip,mon]
 rw[e0] at e;have eq:=sub_eq_zero.mp e
 change (∫u in (0:ℝ)..1,DC.lift (U^n*Y1 h ha) u)=_
 calc _= -(∫u in (0:ℝ)..1,((u^(n+1)*tip a u:ℝ):ℂ)):=by
        rw[←intervalIntegral.integral_neg];apply intervalIntegral.integral_congr;intro u hu;rw[uIcc_of_le zero_le_one] at hu
        change DC.lift U u^n*DC.lift (Y1 h ha) u= -((u^(n+1)*tip a u:ℝ):ℂ)
        rw[liftU hu,profile1 h ha hu,pow_succ];push_cast;ring
      _=_:=by rw[intervalIntegral.integral_ofReal,eq];rfl
def c(a:ℝ):=3*(1+a)
def t(a:ℝ):=4*a/c a
def num(a u:ℝ):= (a*u-1)*(u^2+(1+a)*u^3-a*u^4)/(c a)^2
def q4(a:ℝ):= -(t a)^2/(4*c a)+∫u in (0:ℝ)..1,num a u/normF a u
lemma ce(a:ℝ):(c a:ℂ)=c0 a:=by unfold c c0;push_cast;rfl
lemma te{a:ℝ}(h:0<a):(t a:ℂ)=t1 a:=by unfold t;push_cast;rw[ce,tE h]
lemma integral_sum{a:ℝ}(h:0<a)(ha:a<3):
 2*diff a*integralMoment a 0+integralMoment a 1-t a*integralMoment a 2=∫u in (0:ℝ)..1,num a u/normF a u:=by
 have m(n:ℕ):Continuous (fun u=>mon n u*crop a u):=(continuous_iff_continuousAt.mpr (fun u=>(monD n u).continuousAt)).mul (cropC h ha)
 unfold integralMoment;rw[←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
 have aa:Continuous (fun u=>2*diff a*(mon 0 u*crop a u)):=continuous_const.mul (m 0)
 have bb:Continuous (fun u=>t a*(mon 2 u*crop a u)):=continuous_const.mul (m 2)
 rw[←intervalIntegral.integral_add (f:=fun u=>2*diff a*(mon 0 u*crop a u)) (g:=fun u=>mon 1 u*crop a u) (aa.intervalIntegrable ..) ((m 1).intervalIntegrable ..)]
 rw[←intervalIntegral.integral_sub (f:=fun u=>2*diff a*(mon 0 u*crop a u)+mon 1 u*crop a u) (g:=fun u=>t a*(mon 2 u*crop a u)) ((aa.add (m 1)).intervalIntegrable ..) (bb.intervalIntegrable ..)]
 apply intervalIntegral.integral_congr;intro u hu;rw[uIcc_of_le zero_le_one] at hu
 dsimp only;rw[cropEq hu];unfold mon denc num diff t c;norm_num
 field_simp[(Hor.RN.Core.gpos ha hu).ne',show 1+a≠0 by positivity] <;> ring
theorem exact_quartic{a:ℝ}(h:0<a)(ha:a<3):sc h ha=(q4 a:ℂ):=by
 rw[fourth_moments h ha,explicit_moment h ha,explicit_moment h ha,explicit_moment h ha,←te h,←ce]
 unfold q4;rw[←integral_sum h ha];push_cast;ring
end AdS4CFT3.Planar.Hydro.Variation
