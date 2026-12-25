import AdS4CFT3.HydroSoundSources
/-! # Charge-diffusion channel: a global, divided-difference-free radial identity
The affine polynomial K+cu provides a Wronskian multiplier of the original
odd radial solution. It removes the leading cancellation in the complementary
physical even source without assuming any radial perturbation coefficients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 585000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Charge
open Sound
def wrM{a:ℝ}(ha:a<3)(p:E)(u:ℝ):=
 Hor.RN.d (K a p.1) (mix a p.1) u*flux ha p u-mix a p.1*(f a u:ℂ)*fld ha p u-
  2*p.2*Hor.RN.d (K a p.1) (mix a p.1) u*fld ha p u
lemma wrMD{a u:ℝ}(h:0<a)(ha:a<3){p:E}(un:IsUnit (S ha p))(cn:mix a p.1≠0)(hu:u∈Icc (0:ℝ) 1):
 HasDerivAt (wrM ha p) ((K a p.1^2-2*p.2*mix a p.1)*DC.lift (Y ha p) u) u:=by
 obtain ⟨yd,fl,fd⟩:=charged_shear_equation ha un hu
 have d:=(Hor.RN.dd (K a p.1) (mix a p.1) (u:ℂ)).comp_ofReal
 have sp:=(fst_sector h p cn).1
 apply (((d.fun_mul fd).fun_sub (((fD a u).ofReal_comp.const_mul _).fun_mul yd)).fun_sub ((d.const_mul _).fun_mul yd)).congr_deriv
 rw[←fl,fld_eq ha p hu];unfold Hor.RN.d fp;push_cast
 linear_combination (norm:=ring) -((u:ℂ)^2*fld ha p u)*sp
theorem radial_moment{a:ℝ}(h:0<a)(ha:a<3){p:E}(un:IsUnit (S ha p))(cn:mix a p.1≠0):
 K a p.1*Double.Jsrc ha p=(mix a p.1+p.2*K a p.1)*src ha p-2*p.2*(K a p.1+mix a p.1)+(2*p.2*mix a p.1-K a p.1^2)*mom ha 0 p:=by
 let m:=K a p.1^2-2*p.2*mix a p.1
 have ct:Continuous (fun u:ℝ=>m*DC.lift (Y ha p) u):=continuous_const.mul (DC.liftC _)
 have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun u hu=>wrMD h ha un cn (by simpa only[uIcc_of_le zero_le_one] using hu)) (ct.intervalIntegrable ..)
 have int:(∫u in (0:ℝ)..1,m*DC.lift (Y ha p) u)=m*mom ha 0 p:=by
   rw[intervalIntegral.integral_const_mul];unfold mom;rw[pow_zero,one_mul];rfl
 have W1:wrM ha p 1= -2*p.2*(K a p.1+mix a p.1):=by simp[wrM,Hor.RN.d,(horizon_regular ha p).2.1,(horizon_regular ha p).1]
 have W0:wrM ha p 0=K a p.1*derivUV ha p-(mix a p.1+2*p.2*K a p.1)*src ha p:=by
   unfold wrM;rw[←flux_eq ha un (u:=0) (by norm_num),←fld_eq ha p (u:=0) (by norm_num)];change _*(_*derivUV ha p)-_*_*src ha p-_*_*src ha p=_
   simp[Hor.RN.d,f0];ring
 change (∫u in (0:ℝ)..1,m*DC.lift (Y ha p) u)=wrM ha p 1-wrM ha p 0 at eq
 rw[int,W1,W0] at eq;unfold Double.Jsrc;dsimp only[m] at eq;linear_combination (norm:=ring) eq
def resolved(y τ S M:ℂ):=(y+1/(2*τ))*(y*S-M)-y*(1-τ)/τ
def uvHat(y τ S M:ℂ):=(y+1/(2*τ))*(S-2*τ*M)-2*y*(1-τ)
theorem resolved_trace{a:ℝ}(h:0<a)(ha:a<3){p:E}(un:IsUnit (S ha p)){x τ y:ℂ}(xn:x≠0)(tn:τ≠0)
 (kx:K a p.1=x)(cx:mix a p.1= -x*τ)(sx:p.2=x*y):
 ev ha p=x^2*resolved y τ (src ha p) (mom ha 0 p) ∧
 W ha p 0=x^2*uvHat y τ (src ha p) (mom ha 0 p) ∧ W ha p 1= -x^2*(y-1/(2*τ))*(1-τ):=by
 have cn:mix a p.1≠0:=cx ▸ mul_ne_zero (neg_ne_zero.mpr xn) tn
 have eq:=radial_moment h ha un cn;rw[kx,cx,sx] at eq
 have j:Double.Jsrc ha p=(-τ+x*y)*src ha p-2*x*y*(1-τ)+(-2*x*y*τ-x)*mom ha 0 p:=by
   apply mul_left_cancel₀ xn;linear_combination (norm:=ring) eq
 have b:beta a p= -x/(2*τ):=by unfold beta;rw[kx,cx];field_simp[xn,tn] <;> ring
 refine ⟨?_,?_,?_⟩
 · unfold ev resolved;rw[kx,sx,b,j];field_simp[tn] <;> ring
 · rw[W0 ha un,kx,cx,b,j];unfold uvHat;field_simp[tn] <;> ring
 · rw[horizon,kx,cx,b,sx];ring
end AdS4CFT3.Planar.Hydro.Charge
