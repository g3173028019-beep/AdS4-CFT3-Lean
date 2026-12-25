import AdS4CFT3.RenyiFourExterior
/-! # Four-field STU bulk integral, Gibbons–Hawking term and scalar counterterm
Unit AdS radius. The bulk density is the on-shell trace-reduced Euclidean
STU action (potential plus real Euclidean electric field contractions).
It is *integrated*, rather than defining the action to equal its bolt. -/
noncomputable section
namespace AdS4CFT3.Renyi.Four
open Real Filter Set MeasureTheory
open scoped Topology
def invsum (b:V)(r:ℝ):=sum4 (fun i=>1/(r+b i))
def invsq (b:V)(r:ℝ):=sum4 (fun i=>1/(r+b i)^2)
def ddP (b:V)(r:ℝ):=2*e2 (fun i=>r+b i)
def electricSum(b:V)(r:ℝ):=sum4 (fun i=>(b i)^2/(r+b i)^2)
def bareDensity(b:V)(r:ℝ):=(ddP b r+electricSum b r)/4
def rawBulk(b:V)(h r:ℝ):=∫u in h..r,bareDensity b u
def primitive(b:V)(r:ℝ):=r+(dP b r-r^2*invsum b r)/4
def GHY(b:V)(r:ℝ):= -sqrt (lapse b r)*deriv (fun u=>area b u*sqrt (lapse b u)) r
def ct(b:V)(r:ℝ):=area b r*sqrt (lapse b r)*(sum4 (fun i=>scalarX b i r)/2-1/area b r)
def shrink(b:V)(r:ℝ):=sqrt (1-r^2/P b r)
lemma Vfield(b:V){r:ℝ}(hl:∀i,0<r+b i):
    bareDensity b r=area b r/2*(e2 (fun i=>scalarX b i r)+
      sum4 (fun i=> (2*(b i/(2*(r+b i)^2))^2)/(scalarX b i r)^2)):=by
  have hp:0<P b r:=mul_pos (mul_pos (mul_pos (hl 0) (hl 1)) (hl 2)) (hl 3)
  have ha:0<area b r:=sqrt_pos.mpr hp
  have ha2:area b r*area b r=P b r:=by simpa [pow_two,area] using sq_sqrt hp.le
  have nz(i):r+b i≠0:=(hl i).ne'
  have pot(i j:Fin 4):area b r*(scalarX b i r*scalarX b j r)=P b r/((r+b i)*(r+b j)):=by
    calc _=area b r*(sqrt (area b r))^2/((r+b i)*(r+b j)):=by unfold scalarX;field_simp [nz] <;> ring
         _=_:=by rw [sq_sqrt ha.le,ha2]
  have ele(i:Fin 4):area b r*((2*(b i/(2*(r+b i)^2))^2)/(scalarX b i r)^2)=(b i)^2/(2*(r+b i)^2):=by
    unfold scalarX;rw [show (sqrt (area b r)/(r+b i))^2=area b r/(r+b i)^2 by rw [div_pow,sq_sqrt ha.le]];field_simp [nz,ha.ne'] <;> ring
  have pp:area b r*e2 (fun i=>scalarX b i r)=ddP b r/2:=by
    unfold e2;simp only [mul_add,pot];unfold ddP e2 P;field_simp [nz] <;> ring
  have ee:area b r*sum4 (fun i=>(2*(b i/(2*(r+b i)^2))^2)/(scalarX b i r)^2)=electricSum b r/2:=by
    unfold sum4;simp only [mul_add,ele];unfold electricSum sum4;field_simp [nz] <;> ring
  unfold bareDensity;linarith only [pp,ee]
lemma dpolyD (b:V)(r:ℝ):HasDerivAt (dP b) (ddP b r) r:=by
  have l(i:Fin 4):= (hasDerivAt_id' r).add_const (b i)
  have t(i j k:Fin 4):=((l i).fun_mul (l j)).fun_mul (l k)
  apply ((((t 1 2 3).fun_add (t 0 2 3)).fun_add (t 0 1 3)).fun_add (t 0 1 2)).congr_deriv
  unfold ddP e2;ring
lemma invsumD(b:V){r:ℝ}(hl:∀i,r+b i≠0):HasDerivAt (invsum b) (-invsq b r) r:=by
  have x(i:Fin 4):= (hasDerivAt_const r (1:ℝ)).fun_div ((hasDerivAt_id' r).add_const (b i)) (hl i)
  apply ((((x 0).fun_add (x 1)).fun_add (x 2)).fun_add (x 3)).congr_deriv
  unfold invsq sum4;ring
lemma primitiveD(b:V){r:ℝ}(hl:∀i,r+b i≠0):HasDerivAt (primitive b) (bareDensity b r) r:=by
  have x:=((hasDerivAt_id' r).fun_pow 2).fun_mul (invsumD b hl)
  have h:= (hasDerivAt_id' r).fun_add (((dpolyD b r).fun_sub x).div_const 4)
  apply h.congr_deriv
  have f(i:Fin 4):(b i)^2/(r+b i)^2=1-2*r*(1/(r+b i))+r^2*(1/(r+b i)^2):=by field_simp [hl] <;> ring
  unfold bareDensity electricSum invsum invsq sum4;simp only [f];ring
lemma integral_bulk {x:V}(hx:∀i,0<x i){r:ℝ}(hr:bolt x≤r):rawBulk (params x) (bolt x) r=primitive (params x) r-bolt x:=by
  have nz(u:ℝ)(hu:u∈Icc (bolt x) r)(i:Fin 4):u+params x i≠0:=(line_pos hx hu.1 i).ne'
  have h(u:ℝ)(hu:u∈uIcc (bolt x) r):=primitiveD (params x) (nz u (by simpa [uIcc_of_le hr] using hu))
  have cont:ContinuousOn (bareDensity (params x)) (Icc (bolt x) r):=by
    intro u hu;apply ContinuousAt.continuousWithinAt;unfold bareDensity ddP e2 electricSum sum4;fun_prop (disch:=first | exact pow_ne_zero _ (nz u hu _) | exact nz u hu _ | positivity)
  have base:primitive (params x) (bolt x)=bolt x:=by
    unfold primitive invsum;rw [logarithmic _ (fun i=>(line_pos hx le_rfl i).ne'),pbolt hx];ring
  rw [rawBulk,intervalIntegral.integral_eq_sub_of_hasDerivAt h (by apply ContinuousOn.intervalIntegrable;simpa [uIcc_of_le hr] using cont),base]
lemma GHY_eq(b:V){r:ℝ}(hp:0<P b r)(hu:0<lapse b r):
    GHY b r= -((P b r-r^2)*dP b r/(4*P b r)+(dP b r-2*r)/2):=by
  have ha:0<area b r:=sqrt_pos.mpr hp
  let a:=area b r
  let u:=lapse b r
  let ad:=dP b r/(2*a)
  let ud:=((dP b r-2*r)*a-(P b r-r^2)*ad)/a^2
  have hdP:=dpoly b r
  have hdA:HasDerivAt (area b) ad r:=hdP.sqrt hp.ne'
  have hdU:HasDerivAt (lapse b) ud r:=by
    apply ((hdP.fun_sub ((hasDerivAt_id' r).fun_pow 2)).fun_div hdA ha.ne').congr_deriv
    dsimp [ud,a];ring
  have hd:=hdA.fun_mul (hdU.sqrt hu.ne')
  have an:a≠0:=ha.ne'
  have un:sqrt u≠0:=(sqrt_pos.mpr hu).ne'
  have ident:u*ad+a*ud=dP b r-2*r:=by
    change (P b r-r^2)/a*ad+a*(((dP b r-2*r)*a-(P b r-r^2)*ad)/a^2)=_;field_simp [an] <;> ring
  have ua:u*ad=(P b r-r^2)*dP b r/(2*P b r):=by
    dsimp only [u,lapse,ad];change ((P b r-r^2)/a)*(dP b r/(2*a))=_
    have hA:a^2=P b r:=sq_sqrt hp.le
    rw [←hA];field_simp [ha.ne'] <;> ring
  unfold GHY;rw [hd.deriv]
  change -sqrt u*(ad*sqrt u+a*(ud/(2*sqrt u)))=_
  calc _= -((sqrt u)^2*ad+a*ud/2):=by field_simp [un] <;> ring
       _= -(u*ad+(dP b r-2*r))/2:=by rw [sq_sqrt hu.le];linarith only [ident]
       _=_:=by rw [ua];ring
lemma bulk_GHY {x:V}(hx:∀i,0<x i){r:ℝ}(hr:bolt x≤r)(hu:0<lapse (params x) r):
    rawBulk (params x) (bolt x) r+GHY (params x) r=2*r-dP (params x) r/2-bolt x:=by
  rw [integral_bulk hx hr,GHY_eq _ (poly_pos hx hr) hu];unfold primitive invsum
  rw [logarithmic _ (fun i=>(line_pos hx hr i).ne')]
  field_simp [(poly_pos hx hr).ne'] <;> ring
lemma ct_eq(b:V){r:ℝ}(hl:∀i,0<r+b i)(hu:0<lapse b r):
    ct b r=(dP b r/2-sqrt (area b r))*shrink b r:=by
  have hP:0<P b r:=mul_pos (mul_pos (mul_pos (hl 0) (hl 1)) (hl 2)) (hl 3)
  have hA:0<area b r:=sqrt_pos.mpr hP
  have ha:area b r^2=P b r:=sq_sqrt hP.le
  have e:lapse b r=area b r*(1-r^2/P b r):=by rw [lapse,←ha];field_simp [hA.ne'] <;> ring
  have root:sqrt (lapse b r)=sqrt (area b r)*shrink b r:=by rw [e,sqrt_mul hA.le];rfl
  have X:sum4 (fun i=>scalarX b i r)=sqrt (area b r)*invsum b r:=by simp only [sum4,scalarX,invsum];ring
  have de:dP b r=P b r*invsum b r:=logarithmic b (fun i=>(hl i).ne')
  rw [ct,root,X,de,←ha]
  set a:=area b r;set t:=sqrt a;set s:=shrink b r;set u:=invsum b r
  have ht:t^2=a:=sq_sqrt hA.le
  calc _=(a*t^2*u/2-t)*s:=by field_simp [hA.ne'] <;> ring
       _=_:=by rw [ht];ring
end AdS4CFT3.Renyi.Four
