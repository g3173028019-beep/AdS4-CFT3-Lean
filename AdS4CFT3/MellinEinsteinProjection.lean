import AdS4CFT3.MellinEinsteinMoments
import AdS4CFT3.MellinLongLoop
/-! # Genuine double-pole projection of the pure Einstein R|R one-loop cut
The crossed DD is the published distinct [0040] z³ log z resummation for k=2.
There is a logarithmic term as well as an arctangent term; its apparent
cubic numerator collapses to a linear one after changing variables. This
module computes the residue, before the required tree OPE corrections. -/
namespace AdS4CFT3.MellinEinsteinProjection
open Real MeasureTheory Set Filter Finset MellinInversionZeta MellinInversionResolvent
open MellinInversionSequence MellinEinsteinMoments
open MellinInversionFamily (st physicalEuler)
open MellinInversionCrossed (zz jac)
open MellinInversionTower (block block_eq)
noncomputable section
def pp (w:ℝ):=(11577-232374*w-264855*w^2-43602*w^3)/1024
def qq (w:ℝ):=(135-68580*w-228825*w^2-208440*w^3-23544*w^4)/1024
def rr (w:ℝ):= -9+63*w/4-9*w^2/2-9*w^3/4
def original (z:ℝ):=9*(5-z)*log z/(8*z)+z^3*(pp (1-z)/z^6+
    qq (1-z)*arcsin (sqrt (1-z))/(z^6*sqrt ((1-z)*z))+rr (1-z)*log z/z^6)
def p (i:Fin 4):ℚ:=![11577,-197643,-694872,-529254] i/1024
def q (i:Fin 5):ℚ:=![135,-68040,-433755,-871290,-529254] i/1024
def l (i:Fin 2):ℚ:=![9/2,45/8] i
def cut (x:ℝ):=(∑i:Fin 4,(p i:ℝ)*x^i.val)+(∑i:Fin 5,(q i:ℝ)*x^i.val)*MellinInversionFubini.theta x+
    (∑i:Fin 2,(l i:ℝ)*x^i.val)*log (1+x)
theorem coordinate {x:ℝ}(hx:0<x):original (zz x)=cut x:=by
  have b:0<1+x:=by positivity
  have hs:=sqrt_pos.mpr hx;have hb:=sqrt_pos.mpr b
  have c:1-zz x=x/(1+x):=by unfold zz;field_simp;ring
  have yh:sqrt (zz x)=1/sqrt (1+x):=by rw [zz,sqrt_div (by norm_num:0≤(1:ℝ)),sqrt_one]
  have wh:sqrt (1-zz x)=sqrt x/sqrt (1+x):=by rw [c,sqrt_div hx.le]
  have da:arcsin (sqrt (1-zz x))=arctan (sqrt x):=by rw [arctan_eq_arcsin,wh,sq_sqrt hx.le]
  have h0:0≤1-zz x:=by rw [c];positivity
  have prod:sqrt ((1-zz x)*zz x)=sqrt x/(1+x):=by rw [sqrt_mul h0,wh,yh];field_simp [hb.ne'];nlinarith [sq_sqrt b.le]
  have lg:log (zz x)= -log (1+x):=by simp [zz]
  unfold original cut;rw [da,prod,lg,c];unfold zz pp qq rr MellinInversionFubini.theta
  norm_num [Fin.sum_univ_succ,p,q,l];field_simp [hs.ne',hb.ne'];ring
def aa (n:ℕ):ℚ:=(∑i:Fin 4,p i*P n i.val)+(∑i:Fin 5,q i*Q n i.val)+(∑i:Fin 2,l i*L n i.val)
def bb (n:ℕ):ℚ:=∑i:Fin 5,q i*W n i.val
theorem moments (n:ℕ)(hn:4≤n):∫x,st n 0 x*cut x ∂nu=(aa n:ℝ)+(bb n:ℝ)*π^2:=by
  have e (x:ℝ):st n 0 x*cut x=(∑i:Fin 4,(p i:ℝ)*u n i.val x)+(∑i:Fin 5,(q i:ℝ)*v n i.val x)+(∑i:Fin 2,(l i:ℝ)*w n i.val x):=by
    simp only [cut,u,v,w,mul_add,sum_mul,mul_sum];congr 1
    · congr 1 <;>apply sum_congr rfl <;>intro i _ <;>ring
    · apply sum_congr rfl;intro i _;ring
  have ip (i:Fin 4):Integrable (fun x=>(p i:ℝ)*u n i.val x) nu:=(ui _ _ (by omega)).const_mul _
  have iq (i:Fin 5):Integrable (fun x=>(q i:ℝ)*v n i.val x) nu:=(vi_top _ _ (by omega)).const_mul _
  have il (i:Fin 2):Integrable (fun x=>(l i:ℝ)*w n i.val x) nu:=(wi _ _ (by omega)).const_mul _
  have pq:Integrable (fun x=>(∑i:Fin 4,(p i:ℝ)*u n i.val x)+(∑i:Fin 5,(q i:ℝ)*v n i.val x)) nu:=(integrable_finsetSum univ (fun i _=>ip i)).add (integrable_finsetSum univ (fun i _=>iq i))
  simp_rw [e];rw [integral_add pq (integrable_finsetSum univ (fun i _=>il i)),
    integral_add (integrable_finsetSum _ (fun i _=>ip i)) (integrable_finsetSum _ (fun i _=>iq i)),
    integral_finsetSum _ (fun i _=>ip i),integral_finsetSum _ (fun i _=>iq i),integral_finsetSum _ (fun i _=>il i)]
  simp only [integral_const_mul]
  have P0 (i:Fin 4):∫x,u n i.val x ∂nu=(P n i.val:ℝ):=up _ _ (by omega)
  have Q0 (i:Fin 5):∫x,v n i.val x ∂nu=(Q n i.val:ℝ)+(W n i.val:ℝ)*π^2:=vp_top _ _ (by omega)
  have L0 (i:Fin 2):∫x,w n i.val x ∂nu=(L n i.val:ℝ):=wp _ _ (by omega)
  simp_rw [P0,Q0,L0];simp only [aa,bb,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,sum_mul,mul_add,sum_add_distrib,mul_assoc]
  ring
theorem physical (n:ℕ)(hn:4≤n):∫z,block n z/z*original z ∂mu=(aa n:ℝ)+(bb n:ℝ)*π^2:=by
  rw [jac,←moments n hn];apply integral_congr_ae;filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have h:0<x:=hx;have hz:0<zz x:=by unfold zz;positivity
  rw [coordinate h,←physicalEuler n h,←block_eq n h];field_simp
def normalized (j:ℕ):ℝ:=4*(MellinLongLoop.invNorm j*∫z,MellinLongLoop.kSL j z/z^2*(32768/(9*π^2)*original z) ∂mu)/(MellinTwistFourOPE.a2 j:ℝ)
def factor (j:ℕ):ℚ:=(-64/27)*MellinLongLoop.normQ j
theorem measured (j:ℕ)(hj:2≤j):normalized j=(factor j:ℝ)*((aa (j+2):ℝ)/π^4+(bb (j+2):ℝ)/π^2):=by
  have e:(fun z=>MellinLongLoop.kSL j z/z^2*(32768/(9*π^2)*original z))=ᵐ[mu] fun z=>(MellinLongLoop.kerNorm j*(32768/(9*π^2)))*(block (j+2) z/z*original z):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have h:0<z:=hz.1;unfold MellinLongLoop.kSL;field_simp [pi_ne_zero] <;>ring
  unfold normalized;rw [integral_congr_ae e,integral_const_mul,physical _ (by omega)]
  let I:=MellinLongLoop.invNorm j;let K:=MellinLongLoop.kerNorm j;let g:ℝ:=MellinTwistFourOPE.a2 j
  change 4*(I*(K*(32768/(9*π^2))*(_+_*π^2)))/g=_
  rw [show 4*(I*(K*(32768/(9*π^2))*((aa (j+2):ℝ)+(bb (j+2):ℝ)*π^2)))/g=
    ((-4*1536)*I*K/g)*((-64/27)/π^2)*((aa (j+2):ℝ)+(bb (j+2):ℝ)*π^2) by ring,MellinLongLoop.norm]
  unfold factor;push_cast;field_simp [pi_ne_zero] <;>ring
#print axioms physical
#print axioms measured
end
end AdS4CFT3.MellinEinsteinProjection
