import AdS4CFT3.HydroEvans
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.DSlope
/-! # Actual source-free hydrodynamic quasinormal curve, not a formal ansatz
The local coordinates (physical k², exact applied master source) have
nonsingular Jacobian at the charged boost. The full radial solution therefore
has an honest holomorphic, locally unique zero-source branch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro
def kap(a:ℝ)(p:E):=(c0 a+p.1)/(4*(a:ℂ))
def gm{a:ℝ}(ha:a<3)(p:E):=2*(1-mom ha 0 p)
def hm{a:ℝ}(ha:a<3)(p:E):=kap a p*mom ha 1 p-mom ha 2 p
def F{a:ℝ}(ha:a<3)(p:E):E:=(K a p.1,src ha p)
lemma F0{a:ℝ}(ha:a<3):F ha 0=0:=by apply Prod.ext <;> simp[F,K,src0]
lemma FA{a:ℝ}(ha:a<3):AnalyticAt ℂ (F ha) 0:=(KA a).prod (srcA ha)
lemma kpA(a:ℝ):AnalyticAt ℂ (kap a) 0:=by unfold kap;simp only[div_eq_mul_inv];exact (analyticAt_const.fun_add analyticAt_fst).fun_mul analyticAt_const
lemma gA{a:ℝ}(ha:a<3):AnalyticAt ℂ (gm ha) 0:=analyticAt_const.fun_mul (analyticAt_const.fun_sub (momA ha 0))
lemma hA{a:ℝ}(ha:a<3):AnalyticAt ℂ (hm ha) 0:=((kpA a).fun_mul (momA ha 1)).fun_sub (momA ha 2)
lemma Kform(a:ℝ)(p:E):K a p.1=p.1*kap a p:=by unfold K kap;ring
lemma sform{a:ℝ}(ha:a<3):src ha =ᶠ[𝓝 (0:E)] (fun p=>p.2*gm ha p+p.1*hm ha p):=by
 filter_upwards[good ha] with p e;rw[exact_evans ha e,Kform a p];unfold gm hm;ring
def k0(a:ℝ):ℂ:=c0 a/(4*(a:ℂ))
def h0(a:ℝ):ℂ:=1/(4*(a:ℂ))
def diff(a:ℝ):ℝ:=1/(3*(1+a))
lemma kn{a:ℝ}(h:0<a):k0 a≠0:=by unfold k0 c0;apply div_ne_zero <;> exact_mod_cast (by positivity:_ ≠ (0:ℝ))
lemma kap0(a:ℝ):kap a 0=k0 a:=by simp[kap,k0]
lemma gm0{a:ℝ}(ha:a<3):gm ha 0=1:=by unfold gm;rw[mom0];norm_num
lemma hm0{a:ℝ}(h:0<a)(ha:a<3):hm ha 0=h0 a:=by
 unfold hm;rw[kap0,mom0,mom0];unfold k0 c0 h0;norm_num;field_simp[Complex.ofReal_ne_zero.mpr h.ne'] <;> ring
abbrev fstL:=ContinuousLinearMap.fst ℂ ℂ ℂ
abbrev sndL:=ContinuousLinearMap.snd ℂ ℂ ℂ
def jj(a:ℝ):E→L[ℂ]E:=(k0 a • fstL).prod (sndL+h0 a • fstL)
lemma jd{a:ℝ}(h:0<a)(ha:a<3):HasStrictFDerivAt (F ha) (jj a) 0:=by
 have fst:HasStrictFDerivAt (fun p:E=>p.1) fstL 0:=hasStrictFDerivAt_fst
 have snd:HasStrictFDerivAt (fun p:E=>p.2) sndL 0:=hasStrictFDerivAt_snd
 apply HasStrictFDerivAt.prodMk
 · rw[show (fun p:E=>K a p.1)=(fun p:E=>p.1*kap a p) from funext (Kform a)]
   apply (fst.fun_mul (kpA a).hasStrictFDerivAt).congr_fderiv
   apply ContinuousLinearMap.ext;intro z;change (0:ℂ)*_+kap a 0*z.1=k0 a*z.1;rw[zero_mul,zero_add,kap0]
 · apply HasStrictFDerivAt.congr_of_eventuallyEq _ (sform ha).symm
   apply ((snd.fun_mul (gA ha).hasStrictFDerivAt).fun_add (fst.fun_mul (hA ha).hasStrictFDerivAt)).congr_fderiv
   apply ContinuousLinearMap.ext;intro z;change ((0:ℂ)*_+gm ha 0*z.2)+((0:ℂ)*_+hm ha 0*z.1)=z.2+h0 a*z.1
   rw[gm0,hm0 h ha];ring
lemma jf(a:ℝ)(p:E):jj a p=(k0 a*p.1,p.2+h0 a*p.1):=rfl
def undo(a:ℝ)(y:E):E:=(y.1/k0 a,y.2-h0 a*(y.1/k0 a))
lemma jl{a:ℝ}(h:0<a)(p:E):undo a (jj a p)=p:=by rw[jf];apply Prod.ext <;> simp only[undo,Prod.fst,Prod.snd] <;> field_simp[kn h] <;> ring
lemma jr{a:ℝ}(h:0<a)(p:E):jj a (undo a p)=p:=by rw[jf];apply Prod.ext <;> simp only[undo,Prod.fst,Prod.snd] <;> field_simp[kn h] <;> ring
def iso{a:ℝ}(h:0<a):E≃L[ℂ]E:=ContinuousLinearEquiv.ofBijective (jj a) (LinearMap.ker_eq_bot.mpr (Function.LeftInverse.injective (jl h))) (LinearMap.range_eq_top.mpr (Function.RightInverse.surjective (jr h)))
lemma nonsing{a:ℝ}(h:0<a)(ha:a<3):HasStrictFDerivAt (F ha) (iso h:E→L[ℂ]E) 0:=jd h ha
def back{a:ℝ}(h:0<a)(ha:a<3):E→E:=(nonsing h ha).localInverse (F ha) (iso h) 0
lemma back0{a:ℝ}(h:0<a)(ha:a<3):back h ha 0=0:=by simpa only[back,F0] using (nonsing h ha).localInverse_apply_image
lemma backA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (back h ha) 0:=by
 let R:=(nonsing h ha).toOpenPartialHomeomorph (F ha)
 have hs:(0:E)∈R.source:=(nonsing h ha).mem_toOpenPartialHomeomorph_source
 have q:=R.analyticAt_symm' hs (show AnalyticAt ℂ R 0 from FA ha) (i:=iso h) (show fderiv ℂ R 0=iso h from (nonsing h ha).hasFDerivAt.fderiv)
 change AnalyticAt ℂ (back h ha) (F ha 0) at q;simpa only[F0] using q
def curve{a:ℝ}(h:0<a)(ha:a<3)(x:ℂ):E:=back h ha (x,0)
def rate{a:ℝ}(h:0<a)(ha:a<3)(x:ℂ):ℂ:=(curve h ha x).2
lemma curve0{a:ℝ}(h:0<a)(ha:a<3):curve h ha 0=0:=back0 h ha
lemma curveA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (curve h ha) 0:=(backA h ha).comp (f:=fun x:ℂ=>(x,(0:ℂ))) (x:=0) (analyticAt_id.prod analyticAt_const)
lemma rA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (rate h ha) 0:=analyticAt_snd.comp (f:=curve h ha) (x:=0) (curveA h ha)
lemma r0{a:ℝ}(h:0<a)(ha:a<3):rate h ha 0=0:=by unfold rate;rw[curve0];rfl
lemma backR{a:ℝ}(h:0<a)(ha:a<3):∀ᶠy in 𝓝 (0:E),F ha (back h ha y)=y:=by rw[←F0 ha];exact (nonsing h ha).eventually_right_inverse
theorem true_pole{a:ℝ}(h:0<a)(ha:a<3):∀ᶠx in 𝓝 (0:ℂ),K a (curve h ha x).1=x ∧ src ha (curve h ha x)=0 ∧
 IsUnit (S ha (curve h ha x)) ∧ derivUV ha (curve h ha x)≠0:=by
 have lift:ContinuousAt (fun z:ℂ=>(z,(0:ℂ))) 0:=continuousAt_id.prodMk continuousAt_const
 have iv:=lift.tendsto.eventually (backR h ha)
 have ct: Tendsto (curve h ha) (𝓝 0) (𝓝 0):=curve0 h ha ▸ (curveA h ha).continuousAt.tendsto
 have dt:∀ᶠp in 𝓝 (0:E),derivUV ha p≠0:=(derivUVA ha).continuousAt.tendsto.eventually_ne (by rw[derivUV0];exact one_ne_zero)
 filter_upwards[iv,ct.eventually (good ha),ct.eventually dt] with x e eu ed
 exact ⟨congrArg Prod.fst e,congrArg Prod.snd e,eu,ed⟩
theorem locally_unique{a:ℝ}(h:0<a)(ha:a<3):∀ᶠp in 𝓝 (0:E),src ha p=0→curve h ha (K a p.1)=p:=by
 have l:∀ᶠp in 𝓝 (0:E),back h ha (F ha p)=p:=(nonsing h ha).eventually_left_inverse
 filter_upwards[l] with p q z;unfold curve;change back h ha (K a p.1,0)=p;rw[←z];exact q
lemma dP{a:ℝ}(h:0<a):0<diff a:=by unfold diff;positivity
lemma ident{a:ℝ}(h:0<a):h0 a/k0 a=(diff a:ℂ):=by
 unfold h0 k0 c0 diff;push_cast;field_simp[Complex.ofReal_ne_zero.mpr h.ne'] <;> ring
theorem exact_diffusion{a:ℝ}(h:0<a)(ha:a<3):HasDerivAt (rate h ha) (-(diff a:ℂ)) 0:=by
 have bd:HasStrictFDerivAt (back h ha) ((iso h).symm:E→L[ℂ]E) 0:=by rw[←F0 ha];exact (nonsing h ha).to_localInverse
 have dw:HasDerivAt (fun w:ℂ=>(w,(0:ℂ))) (1,0) 0:=(hasDerivAt_id' _).prodMk (hasDerivAt_const _ (0:ℂ))
 have inv:(iso h).symm ((1,0):E)=(1/k0 a,-(diff a:ℂ)):=by
   apply (iso h).injective;rw[(iso h).apply_symm_apply];change (1,0)=jj a _;rw[jf,←ident h];apply Prod.ext <;> dsimp only <;> field_simp[kn h] <;> ring
 have d:HasDerivAt (curve h ha) (1/k0 a,-(diff a:ℂ)) 0:=(bd.hasFDerivAt.comp_hasDerivAt (f:=fun w:ℂ=>(w,(0:ℂ))) 0 dw).congr_deriv inv
 exact sndL.hasFDerivAt.comp_hasDerivAt (f:=curve h ha) 0 d
theorem analytic_remainder{a:ℝ}(h:0<a)(ha:a<3):∃R:ℂ→ℂ,AnalyticAt ℂ R 0 ∧ ∀x:ℂ,rate h ha x= -(diff a:ℂ)*x+x^2*R x:=by
 let q:=dslope (rate h ha) 0
 let R:=dslope q 0
 refine ⟨R,analyticAt_dslope.mpr (analyticAt_dslope.mpr (rA h ha)),?_⟩
 intro x
 have e:=sub_smul_dslope (rate h ha) 0 x;have d:=sub_smul_dslope q 0 x
 have q0:q 0= -(diff a:ℂ):=by rw[show q 0=deriv (rate h ha) 0 from dslope_same ..,(exact_diffusion h ha).deriv]
 change (x-0)*q x=rate h ha x-rate h ha 0 at e
 change (x-0)*R x=q x-q 0 at d
 rw[r0,sub_zero,sub_zero] at e;rw[sub_zero,q0] at d
 linear_combination -e-x*d
end AdS4CFT3.Planar.Hydro
