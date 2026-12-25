import AdS4CFT3.HorizonRNSeedBound
/-! # Checkable rational enclosures of the critical RN seed
Two explicit degree-15 polynomial barriers bracket the actual ODE solution
throughout [0,1]. Their residual signs use positive rational Bernstein
certificates checked by the kernel. No numerical solver, floating-point
statement, quadrature convention or external certificate is trusted. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.RN.Exceptional.Cert
def eps:ℝ:=1/5000000
def P(u:ℝ):=(815071363/2000000000:ℝ)*u^0+(5705499537/10000000000:ℝ)*u^1+(1956171657/10000000000:ℝ)*u^2+(-2347418717/10000000000:ℝ)*u^3+(78366461/5000000000:ℝ)*u^4+(1371368323/10000000000:ℝ)*u^5+(-85524469/625000000:ℝ)*u^6+(-9969161/2000000000:ℝ)*u^7+(428498809/2500000000:ℝ)*u^8+(-2470511751/10000000000:ℝ)*u^9+(4111523/20000000:ℝ)*u^10+(-552251229/5000000000:ℝ)*u^11+(44830571/1250000000:ℝ)*u^12+(-3013137/625000000:ℝ)*u^13+(-7215217/10000000000:ℝ)*u^14+(1282543/5000000000:ℝ)*u^15
def dP(u:ℝ):=(815071363/2000000000:ℝ)*0*u^0+(5705499537/10000000000:ℝ)*1*u^0+(1956171657/10000000000:ℝ)*2*u^1+(-2347418717/10000000000:ℝ)*3*u^2+(78366461/5000000000:ℝ)*4*u^3+(1371368323/10000000000:ℝ)*5*u^4+(-85524469/625000000:ℝ)*6*u^5+(-9969161/2000000000:ℝ)*7*u^6+(428498809/2500000000:ℝ)*8*u^7+(-2470511751/10000000000:ℝ)*9*u^8+(4111523/20000000:ℝ)*10*u^9+(-552251229/5000000000:ℝ)*11*u^10+(44830571/1250000000:ℝ)*12*u^11+(-3013137/625000000:ℝ)*13*u^12+(-7215217/10000000000:ℝ)*14*u^13+(1282543/5000000000:ℝ)*15*u^14
def prim(u:ℝ):=((815071363/2000000000:ℝ)/1)*u^1+((5705499537/10000000000:ℝ)/2)*u^2+((1956171657/10000000000:ℝ)/3)*u^3+((-2347418717/10000000000:ℝ)/4)*u^4+((78366461/5000000000:ℝ)/5)*u^5+((1371368323/10000000000:ℝ)/6)*u^6+((-85524469/625000000:ℝ)/7)*u^7+((-9969161/2000000000:ℝ)/8)*u^8+((428498809/2500000000:ℝ)/9)*u^9+((-2470511751/10000000000:ℝ)/10)*u^10+((4111523/20000000:ℝ)/11)*u^11+((-552251229/5000000000:ℝ)/12)*u^12+((44830571/1250000000:ℝ)/13)*u^13+((-3013137/625000000:ℝ)/14)*u^14+((-7215217/10000000000:ℝ)/15)*u^15+((1282543/5000000000:ℝ)/16)*u^16
lemma dp(u:ℝ):HasDerivAt P (dP u) u:=by apply (((((((((((((((((hasDerivAt_pow 0 u).const_mul (815071363/2000000000:ℝ)).fun_add ((hasDerivAt_pow 1 u).const_mul (5705499537/10000000000:ℝ))).fun_add ((hasDerivAt_pow 2 u).const_mul (1956171657/10000000000:ℝ))).fun_add ((hasDerivAt_pow 3 u).const_mul (-2347418717/10000000000:ℝ))).fun_add ((hasDerivAt_pow 4 u).const_mul (78366461/5000000000:ℝ))).fun_add ((hasDerivAt_pow 5 u).const_mul (1371368323/10000000000:ℝ))).fun_add ((hasDerivAt_pow 6 u).const_mul (-85524469/625000000:ℝ))).fun_add ((hasDerivAt_pow 7 u).const_mul (-9969161/2000000000:ℝ))).fun_add ((hasDerivAt_pow 8 u).const_mul (428498809/2500000000:ℝ))).fun_add ((hasDerivAt_pow 9 u).const_mul (-2470511751/10000000000:ℝ))).fun_add ((hasDerivAt_pow 10 u).const_mul (4111523/20000000:ℝ))).fun_add ((hasDerivAt_pow 11 u).const_mul (-552251229/5000000000:ℝ))).fun_add ((hasDerivAt_pow 12 u).const_mul (44830571/1250000000:ℝ))).fun_add ((hasDerivAt_pow 13 u).const_mul (-3013137/625000000:ℝ))).fun_add ((hasDerivAt_pow 14 u).const_mul (-7215217/10000000000:ℝ))).fun_add ((hasDerivAt_pow 15 u).const_mul (1282543/5000000000:ℝ))).congr_deriv;unfold dP;norm_num <;>ring
lemma primitive(u:ℝ):HasDerivAt prim (P u) u:=by apply (((((((((((((((((hasDerivAt_pow 1 u).const_mul ((815071363/2000000000)/1:ℝ)).fun_add ((hasDerivAt_pow 2 u).const_mul ((5705499537/10000000000)/2:ℝ))).fun_add ((hasDerivAt_pow 3 u).const_mul ((1956171657/10000000000)/3:ℝ))).fun_add ((hasDerivAt_pow 4 u).const_mul ((-2347418717/10000000000)/4:ℝ))).fun_add ((hasDerivAt_pow 5 u).const_mul ((78366461/5000000000)/5:ℝ))).fun_add ((hasDerivAt_pow 6 u).const_mul ((1371368323/10000000000)/6:ℝ))).fun_add ((hasDerivAt_pow 7 u).const_mul ((-85524469/625000000)/7:ℝ))).fun_add ((hasDerivAt_pow 8 u).const_mul ((-9969161/2000000000)/8:ℝ))).fun_add ((hasDerivAt_pow 9 u).const_mul ((428498809/2500000000)/9:ℝ))).fun_add ((hasDerivAt_pow 10 u).const_mul ((-2470511751/10000000000)/10:ℝ))).fun_add ((hasDerivAt_pow 11 u).const_mul ((4111523/20000000)/11:ℝ))).fun_add ((hasDerivAt_pow 12 u).const_mul ((-552251229/5000000000)/12:ℝ))).fun_add ((hasDerivAt_pow 13 u).const_mul ((44830571/1250000000)/13:ℝ))).fun_add ((hasDerivAt_pow 14 u).const_mul ((-3013137/625000000)/14:ℝ))).fun_add ((hasDerivAt_pow 15 u).const_mul ((-7215217/10000000000)/15:ℝ))).fun_add ((hasDerivAt_pow 16 u).const_mul ((1282543/5000000000)/16:ℝ))).congr_deriv;unfold P;norm_num <;>ring
lemma pe:P 1=1:=by norm_num[P]
lemma slow(u:ℝ):5*(normF a u*dP u-Core.h a u*(P u-eps))=(699/500000000:ℝ)*u^0*(1-u)^17+(122763/5000000000:ℝ)*u^1*(1-u)^16+(228051/1250000000:ℝ)*u^2*(1-u)^15+(75571/62500000:ℝ)*u^3*(1-u)^14+(18716129/10000000000:ℝ)*u^4*(1-u)^13+(151342069/10000000000:ℝ)*u^5*(1-u)^12+(39946669/5000000000:ℝ)*u^6*(1-u)^11+(158382333/5000000000:ℝ)*u^7*(1-u)^10+(501215323/10000000000:ℝ)*u^8*(1-u)^9+(6383203/400000000:ℝ)*u^9*(1-u)^8+(344509137/10000000000:ℝ)*u^10*(1-u)^7+(211399247/10000000000:ℝ)*u^11*(1-u)^6+(25377541/5000000000:ℝ)*u^12*(1-u)^5+(21772353/5000000000:ℝ)*u^13*(1-u)^4+(464947/625000000:ℝ)*u^14*(1-u)^3+(232889/1250000000:ℝ)*u^15*(1-u)^2+(52477/2500000000:ℝ)*u^16*(1-u)^1+(3021/2500000000:ℝ)*u^17*(1-u)^0:=by unfold P dP eps normF Core.h a;ring
lemma fast(u:ℝ):5*(-normF a u*dP u+Core.h a u*(P u+eps))=(701/500000000:ℝ)*u^0*(1-u)^17+(119237/5000000000:ℝ)*u^1*(1-u)^16+(262449/1250000000:ℝ)*u^2*(1-u)^15+(3019/3906250:ℝ)*u^3*(1-u)^14+(51143871/10000000000:ℝ)*u^4*(1-u)^13+(31021931/10000000000:ℝ)*u^5*(1-u)^12+(142599331/5000000000:ℝ)*u^6*(1-u)^11+(127903667/5000000000:ℝ)*u^7*(1-u)^10+(210924677/10000000000:ℝ)*u^8*(1-u)^9+(21873597/400000000:ℝ)*u^9*(1-u)^8+(214334863/10000000000:ℝ)*u^10*(1-u)^7+(139132753/10000000000:ℝ)*u^11*(1-u)^6+(60708459/5000000000:ℝ)*u^12*(1-u)^5+(10637647/5000000000:ℝ)*u^13*(1-u)^4+(663803/625000000:ℝ)*u^14*(1-u)^3+(205611/1250000000:ℝ)*u^15*(1-u)^2+(53523/2500000000:ℝ)*u^16*(1-u)^1+(2979/2500000000:ℝ)*u^17*(1-u)^0:=by unfold P dP eps normF Core.h a;ring
lemma signs{u:ℝ}(h:u∈Icc (0:ℝ) 1):0≤normF a u*dP u-Core.h a u*(P u-eps) ∧
 0≤ -normF a u*dP u+Core.h a u*(P u+eps):=by
 have u0:=h.1;have u1:=sub_nonneg.mpr h.2
 have z:0≤5*(normF a u*dP u-Core.h a u*(P u-eps)):=by rw[slow];positivity
 have w:0≤5*(-normF a u*dP u+Core.h a u*(P u+eps)):=by rw[fast];positivity
 exact ⟨by linarith,by linarith⟩
lemma barrier{p D:ℝ→ℝ}(dp:∀u:ℝ,HasDerivAt p (D u) u)
 (h:∀u∈Icc (0:ℝ) 1,0≤normF a u*D u-Core.h a u*(p u)):
 MonotoneOn (fun u=>p u/Core.mode a u) (Icc (0:ℝ) 1):=by
 have d(u:ℝ)(hi:u∈Icc (0:ℝ) 1):HasDerivAt (fun u=>p u/Core.mode a u)
     ((D u*Core.mode a u-p u*(Core.mode a u*Core.beta a u))/(Core.mode a u)^2) u:=(dp u).fun_div (Core.modeD ah hi) (Core.mode_pos a u).ne'
 apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun u hi=>(d u hi).continuousAt.continuousWithinAt) (fun u hi=>(d u (interior_subset hi)).differentiableAt.differentiableWithinAt)
 intro u hi;have hh:=interior_subset hi
 rw[(d u hh).deriv];apply div_nonneg _ (sq_nonneg _)
 have gr:=Core.gpos ah hh
 have eq:D u*Core.mode a u-p u*(Core.mode a u*Core.beta a u)=Core.mode a u*(normF a u*D u-Core.h a u*(p u))/normF a u:=by
   unfold Core.beta;field_simp[gr.ne'] <;> ring
 rw[eq];exact div_nonneg (mul_nonneg (Core.mode_pos a u).le (h u hh)) gr.le
theorem encloses{u:ℝ}(hh:u∈Icc (0:ℝ) 1):P u-eps≤Core.mode a u ∧ Core.mode a u≤P u+eps:=by
 have lo:=barrier (p:=fun u=>P u-eps) (fun t=>(dp t).sub_const eps) (fun _ hi=>(signs hi).1)
 have up:=barrier (p:=fun u=> -(P u+eps)) (fun t=>((dp t).add_const eps).neg) (fun t hi=>by have h:=(signs hi).2;nlinarith [h])
 have cross:=lo hh (show (1:ℝ)∈Icc 0 1 by norm_num) hh.2
 have more:=up hh (show (1:ℝ)∈Icc 0 1 by norm_num) hh.2
 change (P u-eps)/Core.mode a u≤(P 1-eps)/Core.mode a 1 at cross
 change (-(P u+eps))/Core.mode a u≤(-(P 1+eps))/Core.mode a 1 at more
 rw[pe,Core.mode1,div_one] at cross more
 have m:=Core.mode_pos a u
 have A:=(div_le_iff₀ m).mp cross;have B:=(div_le_iff₀ m).mp more
 have e:0≤eps:=by norm_num[eps]
 constructor <;> nlinarith[mul_nonneg e m.le]
def midpoint:ℝ:=164887084043923/180180000000000
def mass:ℝ:=Core.mode a 0/2+∫u in (0:ℝ)..1,Core.mode a u
lemma midpoint_eq:midpoint=P 0/2+∫u in (0:ℝ)..1,P u:=by
 have cp:Continuous P:=continuous_iff_continuousAt.mpr fun u=>(dp u).continuousAt
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>primitive t) (cp.intervalIntegrable ..)]
 norm_num[midpoint,P,prim]
theorem mass_enclosure:midpoint-3*eps/2≤mass ∧ mass≤midpoint+3*eps/2:=by
 have z:=encloses (u:=0) (by norm_num)
 have cp:Continuous P:=continuous_iff_continuousAt.mpr fun u=>(dp u).continuousAt
 have l:=intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1) zero_le_one
   ((cp.sub continuous_const).intervalIntegrable ..) ((Core.modeC ah).intervalIntegrable ..) (fun _ hi=>(encloses hi).1)
 have r:=intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1) zero_le_one
   ((Core.modeC ah).intervalIntegrable ..) ((cp.add continuous_const).intervalIntegrable ..) (fun _ hi=>(encloses hi).2)
 change (∫u in (0:ℝ)..1,P u-eps)≤_ at l
 change _≤∫u in (0:ℝ)..1,P u+eps at r
 rw[intervalIntegral.integral_sub (cp.intervalIntegrable ..) intervalIntegrable_const,intervalIntegral.integral_const] at l
 rw[intervalIntegral.integral_add (cp.intervalIntegrable ..) intervalIntegrable_const,intervalIntegral.integral_const] at r
 simp only[sub_zero,one_smul] at l r
 unfold mass;rw[midpoint_eq];constructor <;> linarith
end AdS4CFT3.Planar.Hor.RN.Exceptional.Cert

