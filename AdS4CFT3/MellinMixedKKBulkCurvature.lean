import AdS4CFT3.MellinMixedKKBulkEdge
/-! # Physical curvature of the eleven-dimensional mixed cut at maximal charge

Extract the fifth-order remainder of the exact log kernel. In the inward
coordinate h=1−x its normalized density ratio is 1+(2/3)h+(7/15)h²+o(h²),
so that the boundary curvature predicted by the actual bulk integral is 14/15. -/
namespace AdS4CFT3.MellinMixedKKBulkCurvature
open Real Filter
open MellinMixedKKBulkEdge (F y actual coords fzero fder shape density_ratio logmap inward)
open scoped Topology
noncomputable section
def rem5 (u:ℝ):ℝ:=(F u-u-u^3/3)/u^5
theorem fifth:Tendsto rem5 (𝓝[>] 0) (𝓝 (1/5)):=by
  have lim:Tendsto (fun u:ℝ=>u) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have cut:∀ᶠ u:ℝ in 𝓝[>] 0,0<u ∧ u<1:=(show ∀ᶠ u:ℝ in 𝓝[>] 0,0<u from self_mem_nhdsWithin).and (lim.eventually_lt_const (by norm_num))
  have v:∀ᶠ u:ℝ in 𝓝[>] 0,HasDerivAt (fun u=>F u-u-u^3/3) (1/(1-u^2)-1-u^2) u:=by
    filter_upwards [cut] with u hu
    convert! ((fder (by linarith [hu.1]) hu.2).sub (hasDerivAt_id u)).sub ((hasDerivAt_pow 3 u).div_const 3) using 1 <;>norm_num
  have w:∀ᶠ u:ℝ in 𝓝[>] 0,HasDerivAt (fun u=>u^5) (5*u^4) u:=by filter_upwards with u;simpa using (hasDerivAt_pow 5 u)
  have z:∀ᶠ u:ℝ in 𝓝[>] 0,5*u^4≠0:=by filter_upwards [cut] with u hu;have:=hu.1;positivity
  have ratio:Tendsto (fun u:ℝ=>1/(5*(1-u^2))) (𝓝[>] 0) (𝓝 (1/5)):=by
    have c:ContinuousAt (fun u:ℝ=>1/(5*(1-u^2))) 0:=by fun_prop (disch:=norm_num)
    simpa [Function.comp_def] using c.tendsto.comp lim
  have last:Tendsto (fun u:ℝ=>(1/(1-u^2)-1-u^2)/(5*u^4)) (𝓝[>] 0) (𝓝 (1/5)):=by
    apply ratio.congr';filter_upwards [cut] with u hu
    have n:u≠0:=hu.1.ne';have m:1-u^2≠0:=by nlinarith [hu.1,hu.2]
    field_simp [n,m] <;>ring
  apply HasDerivAt.lhopital_zero_nhdsGT v w z _ _ last
  · simpa [fzero,Function.comp_def] using (((fder (u:=0) (by norm_num) (by norm_num)).continuousAt.tendsto.comp lim).sub lim).sub ((lim.pow 3).div_const 3)
  · simpa using lim.pow 5
def second (x:ℝ):ℝ:=2*(actual x/(7/8)-1-2/3*(1-x))/(1-x)^2
theorem curvature:Tendsto second (𝓝[<] 1) (𝓝 (14/15)):=by
  have lim:Tendsto (fun x:ℝ=>x) (𝓝[<] 1) (𝓝 1):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have near:∀ᶠ x:ℝ in 𝓝[<] 1,0<x ∧ x<1:=(lim.eventually_const_lt (by norm_num)).and self_mem_nhdsWithin
  have q:=fifth.comp inward
  change Tendsto (fun x=>rem5 (y x)) _ _ at q
  have a:= (tendsto_const_nhds (x:=(2:ℝ))).mul ((tendsto_const_nhds (x:=(-1/3:ℝ))).add ((((tendsto_const_nhds (x:=(1:ℝ))).add lim).pow 2).mul q))
  apply (show Tendsto (fun x:ℝ=>2*(-1/3+(1+x)^2*rem5 (y x))) (𝓝[<] 1) (𝓝 (14/15)) by convert! a using 2 <;>norm_num).congr'
  filter_upwards [near] with x hx
  have c:=coords hx.1 hx.2
  have e:shape x=1+(y x)^2/3+(y x)^4*rem5 (y x):=by
    unfold shape rem5;rw [logmap hx.1 hx.2];field_simp [c.1.ne'] <;>ring
  unfold second;rw [density_ratio hx.1 hx.2,e,show (y x)^4=((y x)^2)^2 by ring,c.2.2]
  field_simp [show 1-x≠0 by linarith [hx.2]] <;>ring
#print axioms curvature
end
end AdS4CFT3.MellinMixedKKBulkCurvature
