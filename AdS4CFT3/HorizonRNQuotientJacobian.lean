import AdS4CFT3.HorizonRNQuotientSource
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
/-! # The physical pure-energy source and vev are independent local coordinates
The exact Jacobian determinant is nonzero in (η,z), not merely on the
square-root spectral cover. The undetermined contact-dependent ∂ηN cancels.
The only dynamical inputs are the strictly nonzero propagating radial
moment M* and a proved lower bound on the regular Robin coefficient h₀. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Exceptional.Quotient
open Mode Angular Skipping
def axis(z:ℂ):E:=(0,z)
lemma axis0:axis 0=0:=rfl
lemma axisA:AnalyticAt ℂ axis 0:=analyticAt_const.prod analyticAt_id
lemma Kaxis(z:ℂ):K (axis z)= -c:=by simp[K,axis,c]
lemma Saxis(z:ℂ):S (axis z)=κ a+z:=by simp[S,kE,axis]
lemma xaxis(z:ℂ):xo (axis z)=1/2 ∧ xe (axis z)=z:=by
 have o:xo (axis z)=1/2:=by unfold xo;rw[Kaxis];change (-c)^2/(2*(c^2-0))=1/2;field_simp[cne];ring
 refine ⟨o,?_⟩;unfold xe;rw[Saxis,o];unfold κ c;ring
def n1:ℂ:= -2*κ a+(1/2:ℂ)*(L0 a:ℂ)
lemma no0:no 0=n1:=by
 change no (axis 0)=_;unfold no;rw[Saxis,(xaxis 0).1,(xaxis 0).2,axis0,centre.1];unfold n1;ring
lemma dO0:do_ 0=(Exceptional.h0:ℂ):=by
 change do_ (axis 0)=_;unfold do_;rw[Saxis,(xaxis 0).1,(xaxis 0).2,axis0,centre.2,no0,kE]
 unfold Exceptional.h0 Exceptional.e0 n1;rw[kE];push_cast;ring
lemma dOn:do_ 0≠0:=dO0 ▸ Complex.ofReal_ne_zero.mpr central_positive.ne'
def tailZ(p:E):=me p-S p*le p
lemma tailA:AnalyticAt ℂ tailZ 0:=meA.fun_sub (SA.fun_mul leA)
lemma axes(z:ℂ):ne (axis z)=z*le (axis z) ∧ de (axis z)=z*tailZ (axis z):=by
 have h:ne (axis z)=z*le (axis z):=by unfold ne;rw[(xaxis z).2];change _+0*_*_=_;simp[axis]
 refine ⟨h,?_⟩;unfold de tailZ;rw[h,(xaxis z).2];change _+0*_*_-_=_;ring
lemma ne0:ne 0=0:=by simpa only[axis0,zero_mul] using (axes 0).1
lemma de0:de 0=0:=by simpa only[axis0,zero_mul] using (axes 0).2
lemma map0:map 0=0:=by apply Prod.ext <;> simp[map,numerator,source,ne0,de0]
def factor(p:E):=K p/6*(c*(no p*tailZ p-le p*do_ p)+ne p*tailZ p)
lemma factorA:AnalyticAt ℂ factor 0:=(KA.fun_div analyticAt_const (by norm_num)).fun_mul ((analyticAt_const.fun_mul ((noA.fun_mul tailA).fun_sub (leA.fun_mul doA))).fun_add (neA.fun_mul tailA))
lemma strip(z:ℂ):numerator (axis z)=z*factor (axis z):=by
 unfold numerator factor;rw[(axes z).1,(axes z).2];change _*(_+_-0*_*_)=_;ring
def slopeZ:ℂ:=c^2*κ a*(M0 a:ℂ)/3
lemma slopeN:slopeZ≠0:=by
 have k:κ a≠0:=kE a ▸ Complex.ofReal_ne_zero.mpr (krP ah).ne'
 exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 cne) k) (Complex.ofReal_ne_zero.mpr (mnon ah))) (by norm_num)
lemma f0:factor 0=slopeZ:=by
 have k:K 0= -c:=Kaxis 0
 have h:S 0=κ a:=by change S (axis 0)=_;rw[Saxis,add_zero]
 unfold factor tailZ;rw[k,h,centre.1,centre.2,ne0,no0,dO0]
 unfold slopeZ n1 Exceptional.h0 Exceptional.e0;rw[kE];push_cast;ring
def D:E→L[ℂ]ℂ:=fderiv ℂ numerator 0
lemma nz_tangent:D (0,1)=slopeZ:=by
 have z:HasDerivAt axis (0,1) 0:=(hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' (0:ℂ))
 have dc:HasDerivAt (fun z=>numerator (axis z)) (D (0,1)) 0:=numA.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=axis) 0 z
 have q:AnalyticAt ℂ (fun z=>factor (axis z)) 0:=by
   have f:AnalyticAt ℂ factor (axis 0):=factorA
   exact f.comp (f:=axis) (x:=0) axisA
 have ds:HasDerivAt (fun z=>numerator (axis z)) slopeZ 0:=by
   rw[show (fun z=>numerator (axis z))=fun z=>z*factor (axis z) from funext strip]
   apply ((hasDerivAt_id' (0:ℂ)).fun_mul q.differentiableAt.hasDerivAt).congr_deriv
   simp[axis0,f0]
 exact dc.unique ds
def b:ℂ:=D (1,0)
lemma Dform(p:E):D p=b*p.1+slopeZ*p.2:=by
 have e:p=p.1 • ((1,0):E)+p.2 • ((0,1):E):=by apply Prod.ext <;> simp
 calc D p=D (p.1 • ((1,0):E)+p.2 • ((0,1):E)):=congrArg D e
      _=_:=by rw[map_add,map_smul,map_smul,nz_tangent];change _=_;unfold b;change p.1*_+p.2*_=_;ring
def d:ℂ:= -(do_ 0)^2
lemma dn:d≠0:=neg_ne_zero.mpr (pow_ne_zero 2 dOn)
lemma srcD:HasStrictFDerivAt source (d • ContinuousLinearMap.fst ℂ ℂ ℂ) 0:=by
 have d0:=deA.hasStrictFDerivAt;have d1:HasStrictFDerivAt (fun p:E=>p.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) 0:=hasStrictFDerivAt_fst
 rw[show source=(fun i:E=>de i*de i-i.1*(do_ ^ 2) i) from funext (fun p=>by simp only[source,pow_two,Pi.mul_apply])]
 apply ((d0.fun_mul d0).fun_sub (d1.fun_mul (doA.pow 2).hasStrictFDerivAt)).congr_fderiv
 apply ContinuousLinearMap.ext;intro z
 change (de 0*(fderiv ℂ de 0 z)+de 0*(fderiv ℂ de 0 z))-((0:ℂ)*(fderiv ℂ (do_^2) 0 z)+do_ 0^2*z.1)=d*z.1
 rw[de0];unfold d;ring
def jac:E→L[ℂ]E:=D.prod (d • ContinuousLinearMap.fst ℂ ℂ ℂ)
lemma jacD:HasStrictFDerivAt map jac 0:=numA.hasStrictFDerivAt.prodMk srcD
lemma jf(p:E):jac p=(b*p.1+slopeZ*p.2,d*p.1):=by change (D p,d*p.1)=_;rw[Dform]
def undo(p:E):E:=(p.2/d,(p.1-b*(p.2/d))/slopeZ)
lemma jleft(p:E):undo (jac p)=p:=by rw[jf];apply Prod.ext <;> simp only[undo,Prod.fst,Prod.snd] <;> field_simp[dn,slopeN] <;> ring
lemma jright(p:E):jac (undo p)=p:=by rw[jf];apply Prod.ext <;> simp only[undo,Prod.fst,Prod.snd] <;> field_simp[dn,slopeN] <;> ring
def iso:E≃L[ℂ]E:=ContinuousLinearEquiv.ofBijective jac (LinearMap.ker_eq_bot.mpr (Function.LeftInverse.injective jleft)) (LinearMap.range_eq_top.mpr (Function.RightInverse.surjective jright))
theorem nonsingular:HasStrictFDerivAt map (iso:E→L[ℂ]E) 0:=jacD
theorem determinant:(-d*slopeZ)≠0:=mul_ne_zero (neg_ne_zero.mpr dn) slopeN
end AdS4CFT3.Planar.Hor.RN.Exceptional.Quotient

