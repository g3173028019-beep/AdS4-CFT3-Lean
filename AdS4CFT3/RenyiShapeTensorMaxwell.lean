import AdS4CFT3.RenyiShapeTensorWave
import AdS4CFT3.RenyiShapeTensorChart
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! # The undeformed electric field satisfies the genuinely linearized Maxwell equation
This is stronger than merely keeping the old gauge potential. Raising both indices
with the perturbed metric and varying its volume density gives a vanishing
first-order Maxwell source for every radial shape, with no master equation used. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.Tensor
open Real Graviton Filter
open scoped Topology
def density(g:I→J)(Q R:ℝ)(a b:I):ℝ:=sqrt (∏j:I,(g j).x)*electric Q R a b/((g a).x*(g b).x)
def w(y:ℝ→ℝ)(x:Point):=x.ρ^2*y x.r*cos x.τ
def den(Q ρ a e:ℝ):= -2*Q/ρ^2*sqrt (1-(e*a)^2)
def signF(i j:I):ℝ:=if i=0 ∧ j=1 then 1 else if i=1 ∧ j=0 then -1 else 0
lemma dens_eq{R ρ F:ℝ}(r:R≠0)(z:ρ≠0)(f0:F≠0)(P B Q v p b c s e:ℝ)(i j:I):
    density (affine (geom R F P B ρ) (shear R v p b c s) e) Q R i j=
    signF i j*den Q ρ (ρ^2*v*c) e:=by
  let g:=affine (geom R F P B ρ) (shear R v p b c s) e
  have det:(∏j:I,(g j).x)=(2*R^2/ρ^2)^2*(1-(e*(ρ^2*v*c))^2):=by
    norm_num [g,Fin.prod_univ_four,affine,geom,shear,radial,hor,times,time,spread]
    field_simp [f0,z] <;> ring
  have sr:sqrt (∏j:I,(g j).x)=(2*R^2/ρ^2)*sqrt (1-(e*(ρ^2*v*c))^2):=by
    rw [det,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  change sqrt (∏j:I,(g j).x)*electric Q R i j/((g i).x*(g j).x)=_
  rw [sr];fin_cases i <;> fin_cases j <;> norm_num [g,affine,geom,shear,radial,hor,times,time,spread,electric,signF,den] <;>
    field_simp [f0,r,z] <;> ring
def raised(M Q e:ℝ)(y:ℝ→ℝ)(l:Point)(a j:I):ℝ:=
  density (affine (geom l.r (f M Q l.r) 0 0 l.ρ) (shear l.r (y l.r) 0 0 (cos l.τ) (sin l.τ)) e) Q l.r a j
def maxD(M Q e:ℝ)(y:ℝ→ℝ)(x:Point)(j:I):=
  ∑a:I,deriv (fun t=>raised M Q e y (step x a t) a j) 0
def waveD(x:Point)(v p:ℝ)(i:I):ℝ:=if i=0 then x.ρ^2*p*cos x.τ else -x.ρ^2*v*sin x.τ
def derivativeDen(Q ρ a d e:ℝ):=2*Q/ρ^2*e^2*a*d/sqrt (1-(e*a)^2)
lemma den_shape{u:ℝ→ℝ}{a d e:ℝ}(v:HasDerivAt u d 0)(u0:u 0=a)(p:0<1-(e*a)^2)(Q ρ:ℝ):
    HasDerivAt (fun t=>den Q ρ (u t) e) (derivativeDen Q ρ a d e) 0:=by
  have n:1-(e*u 0)^2≠0:=by rw [u0];exact p.ne'
  apply (((((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub ((v.const_mul e).fun_pow 2)).sqrt n)).const_mul (-2*Q/ρ^2)).congr_deriv
  rw [u0];unfold derivativeDen;ring_nf
lemma vanishes(Q ρ a d:ℝ):HasDerivAt (derivativeDen Q ρ a d) 0 0:=by
  have n:1-((0:ℝ)*a)^2≠0:=by norm_num
  have v:=((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub (((hasDerivAt_id' (0:ℝ)).mul_const a).fun_pow 2)).sqrt n
  have h:HasDerivAt (fun e:ℝ=>2*Q/ρ^2*e^2*a*d) 0 0:=by
    simpa using (((((hasDerivAt_id' (0:ℝ)).fun_pow 2).const_mul (2*Q/ρ^2)).mul_const a).mul_const d)
  apply (h.fun_div v (by simp)).congr_deriv
  norm_num
lemma wD{y:ℝ→ℝ}{p:ℝ}{x:Point}(v:HasDerivAt y p x.r)(i:I)(h:i=0 ∨ i=1):
    HasDerivAt (fun t=>w y (step x i t)) (waveD x (y x.r) p i) 0:=by
  have tr:HasDerivAt (fun t:ℝ=>y (x.r+t)) p 0:=by
    have e:HasDerivAt y p (x.r+0):=by simpa
    simpa only [Function.comp_def,mul_one] using e.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add x.r)
  rcases h with rfl|rfl
  · simpa [w,step,waveD] using (tr.const_mul (x.ρ^2)).mul_const (cos x.τ)
  · have t:=((hasDerivAt_id' (0:ℝ)).const_add x.τ).cos.const_mul (x.ρ^2*y x.r)
    convert t using 1 <;> simp [w,step,waveD] <;> ring
lemma eq_max{M Q:ℝ}{x:Point}{y:ℝ→ℝ}{p:ℝ}(r:x.r≠0)(z:x.ρ≠0)(f0:f M Q x.r≠0)(v:HasDerivAt y p x.r)
    {e:ℝ}(s:0<1-(e*w y x)^2)(j:I):
    maxD M Q e y x j=∑a:I,signF a j*derivativeDen Q x.ρ (w y x) (waveD x (y x.r) p a) e:=by
  apply Finset.sum_congr rfl;intro a _
  have eq:(fun t=>raised M Q e y (step x a t) a j)=ᶠ[𝓝 0]
     (fun t=>signF a j*den Q (step x a t).ρ (w y (step x a t)) e):=by
    have cR:ContinuousAt (fun t=>(step x a t).r) 0:=by unfold step;split_ifs <;> fun_prop
    have cZ:ContinuousAt (fun t=>(step x a t).ρ) 0:=by unfold step;split_ifs <;> fun_prop
    have ff:ContinuousAt (f M Q) ((fun t:ℝ=>(step x a t).r) 0):=by simpa using (f_deriv M Q r).continuousAt
    have cF:=ff.comp (f:=fun t:ℝ=>(step x a t).r) cR
    have hr:∀ᶠ t:ℝ in 𝓝 0,(step x a t).r≠0:=cR.eventually_ne (by simpa)
    have hz:∀ᶠ t:ℝ in 𝓝 0,(step x a t).ρ≠0:=cZ.eventually_ne (by simpa)
    have hf:∀ᶠ t:ℝ in 𝓝 0,f M Q (step x a t).r≠0:=cF.eventually_ne (by simpa)
    filter_upwards [hr,hz,hf] with t ht hu hv using dens_eq ht hu hv 0 0 Q _ 0 0 _ _ e a j
  rw [eq.deriv_eq]
  by_cases h:a=0 ∨ a=1
  · have c:∀t,(step x a t).ρ=x.ρ:=by rcases h with rfl|rfl <;> simp [step]
    simp_rw [c]
    exact ((den_shape (wD v a h) (by simp) s Q x.ρ).const_mul (signF a j)).deriv
  · have z0:signF a j=0:=by unfold signF;simp [not_or.mp h]
    simp [z0]
/-- Linearized Maxwell is identically satisfied for arbitrary C¹ y; it does not supply an
independently imposed condition on the Einstein mode. -/
theorem maxwell{M Q:ℝ}{x:Point}{y:ℝ→ℝ}{p:ℝ}(r:x.r≠0)(z:x.ρ≠0)(f0:f M Q x.r≠0)(v:HasDerivAt y p x.r)(j:I):
    HasDerivAt (fun e=>maxD M Q e y x j) 0 0:=by
  have h:HasDerivAt (fun e=>∑a:I,signF a j*derivativeDen Q x.ρ (w y x) (waveD x (y x.r) p a) e) (∑a:I,signF a j*0) 0:=by
    apply HasDerivAt.fun_sum;intro a _;exact (vanishes _ _ _ _).const_mul _
  simp only [mul_zero,Finset.sum_const_zero] at h;apply h.congr_of_eventuallyEq
  have c:ContinuousAt (fun e:ℝ=>1-(e*w y x)^2) 0:=by fun_prop
  filter_upwards [c.eventually (Ioi_mem_nhds (by simp: (0:ℝ)<1-(0*w y x)^2))] with e he using eq_max r z f0 v he j
end AdS4CFT3.Renyi.Shape.Tensor
