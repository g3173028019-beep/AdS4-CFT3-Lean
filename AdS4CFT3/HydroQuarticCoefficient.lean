import AdS4CFT3.HydroVariation
/-! # Physical k⁴ coefficient from the actual holomorphic QNM
Divide the exact on-shell Evans identity by physical k² smoothly with the
analytic divided difference at its zero. Differentiate this identity rather
than interchanging a putative formal dispersion series with a radial ODE. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Variation
open Hor.RN.Mode (U)
def sbar{a:ℝ}(h:0<a)(ha:a<3):ℂ→ℂ:=dslope (rate h ha) 0
def sc{a:ℝ}(h:0<a)(ha:a<3):ℂ:=deriv (sbar h ha) 0
def tc{a:ℝ}(h:0<a)(ha:a<3)(x:ℂ):=4*(a:ℂ)/(c0 a+tt h ha x)
def M1{a:ℝ}(h:0<a)(ha:a<3)(n:ℕ):=cut 1 (U^n*Y1 h ha)
lemma cn{a:ℝ}(h:0<a):c0 a≠0:=by unfold c0;exact_mod_cast (by positivity:3*(1+a)≠(0:ℝ))
lemma tE{a:ℝ}(h:0<a):t1 a=4*(a:ℂ)/c0 a:=by unfold t1 k0;field_simp[Complex.ofReal_ne_zero.mpr h.ne'] <;> ring
lemma stA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (sbar h ha) 0:=analyticAt_dslope.mpr (rA h ha)
lemma st0{a:ℝ}(h:0<a)(ha:a<3):sbar h ha 0= -(diff a:ℂ):=by unfold sbar;rw[dslope_same,(exact_diffusion h ha).deriv]
lemma stE{a:ℝ}(h:0<a)(ha:a<3)(x:ℂ):rate h ha x=x*sbar h ha x:=by
 have h:=sub_smul_dslope (rate h ha) 0 x;rw[sub_zero,r0,sub_zero,smul_eq_mul] at h;exact h.symm
lemma tzero{a:ℝ}(h:0<a)(ha:a<3):tt h ha 0=0:=by unfold tt;rw[curve0];rfl
lemma tv0{a:ℝ}(h:0<a)(ha:a<3):tc h ha 0=t1 a:=by unfold tc;rw[tzero,add_zero,tE h]
lemma tvD{a:ℝ}(h:0<a)(ha:a<3):HasDerivAt (tc h ha) (-(t1 a)^2/c0 a) 0:=by
 have z:c0 a+tt h ha 0≠0:=by rw[tzero,add_zero];exact cn h
 apply ((hasDerivAt_const (0:ℂ) (4*(a:ℂ))).fun_div ((hasDerivAt_const (0:ℂ) (c0 a)).fun_add (inverseslope h ha)) z).congr_deriv
 rw[tzero,tE h];field_simp[cn h] <;> ring
lemma tvE{a:ℝ}(h:0<a)(ha:a<3):∀ᶠx in 𝓝 (0:ℂ),tt h ha x=x*tc h ha x:=by
 have ca:ContinuousAt (fun x=>c0 a+tt h ha x) 0:=continuousAt_const.add (inverseslope h ha).continuousAt
 have nz:c0 a+tt h ha 0≠0:=by rw[tzero,add_zero];exact cn h
 filter_upwards[true_pole h ha,ca.tendsto.eventually_ne nz] with x on ne
 have k:tt h ha x*(c0 a+tt h ha x)/(4*(a:ℂ))=x:=on.1
 unfold tc;field_simp[Complex.ofReal_ne_zero.mpr h.ne'] at k;field_simp[ne]
 linear_combination (norm:=ring) k
lemma mD{a:ℝ}(h:0<a)(ha:a<3)(n:ℕ):HasDerivAt (cm h ha 1 n) (M1 h ha n) 0:=by
 let L:X→L[ℂ]X:=(ContinuousLinearMap.mul ℂ X) (U^n)
 have y:HasDerivAt (fun x=>U^n*Yb h ha x) (U^n*Y1 h ha) 0:=L.hasFDerivAt.comp_hasDerivAt (f:=Yb h ha) 0 (y10 h ha)
 exact (cut 1).hasFDerivAt.comp_hasDerivAt (f:=fun x=>U^n*Yb h ha x) 0 y
lemma cM{a:ℝ}(h:0<a)(ha:a<3)(n:ℕ):cm h ha 1 n 0=1/((n:ℂ)+2):=by rw[cm0 h ha (by norm_num) n];simp
def stripped{a:ℝ}(h:0<a)(ha:a<3)(x:ℂ):=2*sbar h ha x*(1-cm h ha 1 0 x)+cm h ha 1 1 x-tc h ha x*cm h ha 1 2 x
lemma stripped0{a:ℝ}(h:0<a)(ha:a<3):stripped h ha 0=0:=by
 unfold stripped;rw[st0,tv0,cM,cM,cM,tE h];unfold diff c0;push_cast;field_simp[show 1+(a:ℂ)≠0 by exact_mod_cast (by positivity:1+a≠(0:ℝ))] <;> ring
lemma strippedE{a:ℝ}(h:0<a)(ha:a<3):stripped h ha =ᶠ[𝓝 (0:ℂ)] (fun _=>0):=by
 filter_upwards[true_pole h ha,tvE h ha] with x ok tv
 by_cases z:x=0
 · rw[z,stripped0]
 · have a0:=exact_evans ha ok.2.2.1;rw[ok.2.1,ok.1] at a0
   change (0:ℂ)=2*rate h ha x*(1-cm h ha 1 0 x)+x*cm h ha 1 1 x-tt h ha x*cm h ha 1 2 x at a0
   rw[stE h ha,tv] at a0;apply mul_left_cancel₀ z;change x*stripped h ha x=x*0
   unfold stripped;linear_combination (norm:=ring) -a0
theorem fourth_moments{a:ℝ}(h:0<a)(ha:a<3):
 sc h ha= -2*(diff a:ℂ)*M1 h ha 0-M1 h ha 1+t1 a*M1 h ha 2-(t1 a)^2/(4*c0 a):=by
 have sd:HasDerivAt (sbar h ha) (sc h ha) 0:=(stA h ha).differentiableAt.hasDerivAt
 have d0:=(sd.const_mul 2).fun_mul ((hasDerivAt_const (0:ℂ) (1:ℂ)).fun_sub (mD h ha 0))
 have d:=(d0.fun_add (mD h ha 1)).fun_sub ((tvD h ha).fun_mul (mD h ha 2))
 have dc:HasDerivAt (stripped h ha) 0 0:=(hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq (strippedE h ha)
 have eq:=d.unique dc;rw[st0,tv0,cM,cM] at eq
 norm_num at eq
 linear_combination (norm:=ring) eq
theorem fourth_order_dispersion{a:ℝ}(h:0<a)(ha:a<3):∃R:ℂ→ℂ,AnalyticAt ℂ R 0 ∧
 ∀x:ℂ,rate h ha x= -(diff a:ℂ)*x+sc h ha*x^2+x^3*R x:=by
 let g:=dslope (sbar h ha) 0;let R:=dslope g 0
 refine ⟨R,analyticAt_dslope.mpr (analyticAt_dslope.mpr (stA h ha)),?_⟩
 intro x;have d:=sub_smul_dslope (sbar h ha) 0 x;have e:=sub_smul_dslope g 0 x
 have o:g 0=sc h ha:=dslope_same ..
 change (x-0)*g x=sbar h ha x-sbar h ha 0 at d
 change (x-0)*R x=g x-g 0 at e
 rw[sub_zero,st0] at d;rw[sub_zero,o] at e
 rw[stE h ha];linear_combination (norm:=ring) -x*d-x^2*e
end AdS4CFT3.Planar.Hydro.Variation
