import AdS4CFT3.MellinMixedKKAngularLaw
import Mathlib.Analysis.Calculus.LHopital
/-! # The outer-edge value and slope of the actual eleven-dimensional cut

Both projected densities vanish at maximal internal charge, so dividing
their endpoint values would give 0/0. A one-sided expansion of the true
logarithmic density gives the normalized ratio 7/8 and its inward
logarithmic slope 2/3. -/
namespace AdS4CFT3.MellinMixedKKBulkEdge
open Real Filter Set
open MellinMixedKKLogDensity (L)
open MellinKKPhaseMoment (K density)
open scoped Topology
noncomputable section
def F (y:ℝ):ℝ:=(log (1+y)-log (1-y))/2
def y (x:ℝ):ℝ:=sqrt (1-x^2)
def shape (x:ℝ):ℝ:=L x/y x
def actual (x:ℝ):ℝ:=(224/(5*π)*x^6*L x)/(K*density x)
theorem coords {x:ℝ}(hx:0<x)(h:x<1):0<y x ∧ y x<1 ∧ (y x)^2=1-x^2:=by
  have v:0<1-x^2:=by nlinarith
  unfold y;exact ⟨sqrt_pos.mpr v,(sqrt_lt' (by norm_num)).mpr (by nlinarith),sq_sqrt v.le⟩
theorem logmap {x:ℝ}(hx:0<x)(h:x<1):L x=F (y x):=by
  obtain ⟨yp,yl,y2⟩:=coords hx h
  have a:1+y x≠0:=by positivity
  have b:1-y x≠0:=by linarith
  have e:(1+y x)*(1-y x)=x^2:=by nlinarith
  have q:=congrArg log e;rw [log_mul a b,log_pow] at q
  change log (1+y x)-log x=_;unfold F;norm_num1 at q;linear_combination q/2
theorem density_ratio {x:ℝ}(hx:0<x)(h:x<1):actual x=(7/8)*shape x:=by
  unfold actual K density shape;change _=(7/8)*(L x/sqrt (1-x^2))
  field_simp [pi_ne_zero,hx.ne',(coords hx h).1.ne'] <;>ring
theorem fder {u:ℝ}(lo:-1<u)(hi:u<1):HasDerivAt F (1/(1-u^2)) u:=by
  have a:=((hasDerivAt_id u).const_add 1).log (by change 1+u≠0;linarith)
  have b:=((hasDerivAt_id u).const_sub 1).log (by change 1-u≠0;linarith)
  convert! (a.sub b).div_const 2 using 1
  have h:1-u^2≠0:=by have t:0<(1-u)*(1+u):=mul_pos (by linarith) (by linarith);nlinarith
  dsimp only [id_eq];field_simp [h,show 1+u≠0 by linarith,show 1-u≠0 by linarith] <;>ring
theorem fzero:F 0=0:=by simp [F]
def rem (u:ℝ):ℝ:=(F u-u)/u^3
theorem cubic:Tendsto rem (𝓝[>] 0) (𝓝 (1/3)):=by
  have lim:Tendsto (fun u:ℝ=>u) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have cut:∀ᶠ u:ℝ in 𝓝[>] 0,0<u ∧ u<1:=(show ∀ᶠ u:ℝ in 𝓝[>] 0,0<u from self_mem_nhdsWithin).and (lim.eventually_lt_const (by norm_num))
  have v:∀ᶠ u:ℝ in 𝓝[>] 0,HasDerivAt (fun u=>F u-u) (1/(1-u^2)-1) u:=by
    filter_upwards [cut] with u hu;exact (fder (by linarith [hu.1]) hu.2).sub (hasDerivAt_id u)
  have w:∀ᶠ u:ℝ in 𝓝[>] 0,HasDerivAt (fun u=>u^3) (3*u^2) u:=by
    filter_upwards with u;simpa using (hasDerivAt_pow 3 u)
  have z:∀ᶠ u:ℝ in 𝓝[>] 0,3*u^2≠0:=by filter_upwards [cut] with u hu;have:=hu.1;positivity
  have ratio:Tendsto (fun u:ℝ=>1/(3*(1-u^2))) (𝓝[>] 0) (𝓝 (1/3)):=by
    have c:ContinuousAt (fun u:ℝ=>1/(3*(1-u^2))) 0:=by fun_prop (disch:=norm_num)
    simpa [Function.comp_def] using c.tendsto.comp lim
  have last:Tendsto (fun u:ℝ=>(1/(1-u^2)-1)/(3*u^2)) (𝓝[>] 0) (𝓝 (1/3)):=by
    apply ratio.congr';filter_upwards [cut] with u hu
    have n:u≠0:=hu.1.ne';have m:1-u^2≠0:=by nlinarith [hu.1,hu.2]
    field_simp [n,m] <;>ring
  apply HasDerivAt.lhopital_zero_nhdsGT v w z _ _ last
  · simpa [fzero,Function.comp_def] using ((fder (u:=0) (by norm_num) (by norm_num)).continuousAt.tendsto.comp lim).sub lim
  · simpa using lim.pow 3
theorem inward:Tendsto y (𝓝[<] 1) (𝓝[>] 0):=by
  have lim:Tendsto (fun x:ℝ=>x) (𝓝[<] 1) (𝓝 1):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have near:∀ᶠ x:ℝ in 𝓝[<] 1,0<x ∧ x<1:=(lim.eventually_const_lt (by norm_num)).and self_mem_nhdsWithin
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have cy:Continuous y:=by unfold y;fun_prop
    have t:Tendsto y (𝓝[<] 1) (𝓝 (y 1)):=cy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [show y 1=0 by norm_num [y]] at t
  · filter_upwards [near] with x hx;exact (coords hx.1 hx.2).1
theorem limits:Tendsto actual (𝓝[<] 1) (𝓝 (7/8)) ∧
    Tendsto (fun x=>(actual x/(7/8)-1)/(1-x)) (𝓝[<] 1) (𝓝 (2/3)):=by
  have lim:Tendsto (fun x:ℝ=>x) (𝓝[<] 1) (𝓝 1):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have near:∀ᶠ x:ℝ in 𝓝[<] 1,0<x ∧ x<1:=(lim.eventually_const_lt (by norm_num)).and self_mem_nhdsWithin
  have cr:=cubic.comp inward
  have yl:Tendsto y (𝓝[<] 1) (𝓝 0):=tendsto_nhdsWithin_iff.mp inward |>.1
  change Tendsto (fun x=>rem (y x)) _ _ at cr
  have e:∀ᶠ x:ℝ in 𝓝[<] 1,actual x=(7/8)*(1+y x^2*rem (y x)):=by
    filter_upwards [near] with x hx
    rw [density_ratio hx.1 hx.2];unfold shape rem;rw [logmap hx.1 hx.2]
    field_simp [(coords hx.1 hx.2).1.ne'] <;>ring
  constructor
  · have v:=(tendsto_const_nhds (x:=(7/8:ℝ))).mul ((tendsto_const_nhds (x:=(1:ℝ))).add ((yl.pow 2).mul cr))
    simpa using v.congr' (e.mono fun _ a=>a.symm)
  · have q:=((tendsto_const_nhds (x:=(1:ℝ))).add lim).mul cr
    apply (show Tendsto (fun x:ℝ=>(1+x)*rem (y x)) (𝓝[<] 1) (𝓝 (2/3)) by convert! q using 2 <;>norm_num).congr'
    filter_upwards [near,e] with x hx eq;rw [eq,(coords hx.1 hx.2).2.2]
    field_simp [show 1-x≠0 by linarith [hx.2]] <;>ring
#print axioms limits
end
end AdS4CFT3.MellinMixedKKBulkEdge
