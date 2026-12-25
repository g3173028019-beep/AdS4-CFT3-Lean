import AdS4CFT3.RenyiFlavorCurrent
/-! # Sharp concavity criterion on the constrained real flavor simplex
This is the Hessian of a particular classical on-shell branch. Neither a
change of thermodynamic phase nor instability of an exact finite-N
partition function follows from its sign. -/
noncomputable section
namespace AdS4CFT3.Renyi.Flavored
open Real Filter Set Four
open scoped Topology
def line(x v:V)(t:ℝ):V:=fun i=>x i+t*v i
def rel(x v:V):V:=fun i=>v i/x i
def sigma(x:V):=sum4 (fun i=>x i^2)
def quadratic(x v:V):=bolt x/4*((sum4 (rel x v))^2-2*sigma (rel x v))
lemma sigma_nonneg(x:V):0≤sigma x:=by unfold sigma sum4;positivity
lemma sigma_pos {x:V}(hp:∀i,0<x i):0<sigma x:=by have t:=hp 0;unfold sigma sum4;positivity
lemma dline (x v:V)(t:ℝ)(i:Fin 4):HasDerivAt (fun s=>line x v s i) (v i) t:=by
  apply (((hasDerivAt_id' t).mul_const (v i)).const_add (x i)).congr_deriv;ring
lemma lineD {x v:V}{t:ℝ}(hp:∀i,0<line x v t i):
    HasDerivAt (fun s=>bolt (line x v s)) (bolt (line x v t)*sum4 (rel (line x v t) v)/2) t:=by
  have h(i:Fin 4):HasDerivAt (fun s=>line x v s i) (2*(v i/2)) t:=by convert dline x v t i using 1 <;> ring
  apply (log_bolt h hp).congr_deriv
  unfold sum4 rel;ring
lemma line0(x v:V):line x v 0=x:=by funext i;simp [line]
theorem hessian {x:V}(hp:∀i,0<x i)(v:V):
    HasDerivAt (deriv (fun s=>bolt (line x v s))) (quadratic x v) 0:=by
  have z:=line0 x v
  have h0:∀i,0<line x v 0 i:=by rwa [z]
  have hc:∀ᶠ t:ℝ in 𝓝 0,∀i,0<line x v t i:=Filter.eventually_all.mpr (fun i=>(dline x v 0 i).continuousAt.tendsto.eventually_const_lt (h0 i))
  have eq:deriv (fun s=>bolt (line x v s))=ᶠ[𝓝 0] (fun t=>bolt (line x v t)*sum4 (rel (line x v t) v)/2):=hc.mono (fun t ht=>(lineD ht).deriv)
  have d(i:Fin 4):HasDerivAt (fun t=>rel (line x v t) v i) (-((v i)/(x i))^2) 0:=by
    apply ((hasDerivAt_const 0 (v i)).fun_div (dline x v 0 i) (h0 i).ne').congr_deriv;rw [z];field_simp [(hp i).ne'] <;> ring
  have dd:=(((d 0).fun_add (d 1)).fun_add (d 2)).fun_add (d 3)
  have hh:=(((lineD h0).fun_mul dd).div_const 2).congr_of_eventuallyEq eq
  apply hh.congr_deriv;rw [z];unfold quadratic sigma sum4 rel;ring
lemma cauchy(x y:V):(contraction x y)^2≤sigma x*sigma y:=by
  simpa only [Fin.sum_univ_four,contraction,sigma,sum4] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
def projected(x:V):V:=fun i=>1-(2/sigma x)*x i
lemma projection {x:V}(hp:∀i,0<x i)(hs:sum4 x=2):
    sigma (projected x)=4-4/sigma x ∧ sum4 (projected x)=4-4/sigma x ∧ contraction x (projected x)=0:=by
  have z:=(sigma_pos hp).ne'
  have H:sigma (projected x)=4-2*(2/sigma x)*sum4 x+(2/sigma x)^2*sigma x:=by
    unfold projected sigma sum4;ring
  have S:sum4 (projected x)=4-(2/sigma x)*sum4 x:=by unfold projected sum4;ring
  have Z:contraction x (projected x)=sum4 x-(2/sigma x)*sigma x:=by unfold contraction projected sigma sum4;ring
  rw [H,S,Z,hs];constructor <;> first | (constructor <;> field_simp [z] <;> ring) | (field_simp [z] <;> ring)
lemma tangent_bound {x w:V}(hp:∀i,0<x i)(hs:sum4 x=2)(ho:contraction x w=0):
    (sum4 w)^2≤(4-4/sigma x)*sigma w:=by
  have e:contraction (projected x) w=sum4 w-(2/sigma x)*contraction x w:=by unfold projected contraction sum4;ring
  have h:=cauchy (projected x) w
  rwa [e,ho,mul_zero,sub_zero,(projection hp hs).1] at h
lemma simplex {x:V}(hs:sum4 x=2):1≤e2 x ↔ sigma x≤2:=by
  have e:(sum4 x)^2=sigma x+2*e2 x:=by simp only [sum4,sigma,e2];ring
  rw [hs] at e;constructor <;> intro a <;> linarith
theorem concave_iff {x:V}(hp:∀i,0<x i)(hs:sum4 x=2):
    (∀v:V,sum4 v=0→deriv (deriv (fun t=>bolt (line x v t))) 0≤0) ↔ 1≤e2 x:=by
  rw [simplex hs]
  have sx:=sigma_pos hp
  constructor
  · intro h;by_contra! bad
    let w:=projected x
    let v:V:=fun i=>x i*w i
    have tv:sum4 v=0:=(projection hp hs).2.2
    have rwv:rel x v=w:=by funext i;dsimp [rel,v];field_simp [(hp i).ne']
    have N:2<4-4/sigma x:=by have h:4/sigma x<2:=(div_lt_iff₀ sx).2 (by linarith);linarith
    have hv:=h v tv;rw [(hessian hp v).deriv,quadratic,rwv,(projection hp hs).2.1,(projection hp hs).1] at hv
    have NN:0<(4-4/sigma x)^2-2*(4-4/sigma x):=by nlinarith only [mul_pos (by linarith:0<4-4/sigma x) (show 0<4-4/sigma x-2 by linarith)]
    exact (not_lt_of_ge hv) (mul_pos (div_pos (hpos hp) (by norm_num)) NN)
  · intro hsx v hv
    have ort:contraction x (rel x v)=0:=by
      rw [←hv];unfold contraction sum4 rel;field_simp [(hp 0).ne',(hp 1).ne',(hp 2).ne',(hp 3).ne'] <;> ring
    have hb:=tangent_bound hp hs ort
    have K:4-4/sigma x≤2:=by have h:2≤4/sigma x:=(le_div_iff₀ sx).2 (by linarith);linarith
    have h':=(mul_le_mul_of_nonneg_right K (sigma_nonneg (rel x v)))
    rw [(hessian hp v).deriv,quadratic]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hpos hp).le (by norm_num)) (by linarith only [hb,h'])
theorem concave_has_exterior {x:V}(hp:∀i,0<x i)(hs:sum4 x=2)(hc:∀v:V,sum4 v=0→deriv (deriv (fun t=>bolt (line x v t))) 0≤0)
    {q:ℝ}(hq:0<q){r:ℝ}(hr:bolt (flavor q x)<r):0<lapse (params (flavor q x)) r:=by
  have hκ:1≤kappa q:=by unfold kappa;apply (le_div_iff₀ hq).2;linarith
  have t:=flavor_sum hq hs
  apply outer (flavor_pos hq hp) (by linarith [show 0<2/q by positivity]) _ hr
  rw [show e2 (flavor q x)=(kappa q)^2*e2 x by unfold e2 flavor;ring]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hκ) ((concave_iff hp hs).mp hc)
end AdS4CFT3.Renyi.Flavored
