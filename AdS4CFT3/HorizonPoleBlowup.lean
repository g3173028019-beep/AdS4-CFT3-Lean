import AdS4CFT3.HorizonPhysicalArcs
/-! # The neutral retarded Green function really diverges across the pole
We work on the physical real slice with x=s−K²/6 held fixed. Every small
negative x has an isolated pole, a nonzero numerator, a genuine punctured
divergence of |G|, and a separate exact zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.Arcs
open Graph OddK Infall
def green(k x:ℝ):=Master.response k (freq k x) (A (freq k x) k) (B (freq k x) k)
lemma green_eq(k x:ℝ):green k x=normal k x/source k x:=rfl
lemma k_around{k x:ℝ}(h:OpenBox k x):∀ᶠ j:ℝ in 𝓝 k,OpenBox j x:=
 (continuous_id.prodMk (continuous_const (y:=x))).continuousAt.tendsto.eventually (openB.mem_nhds h)
private lemma slice {F:ℝ→ℝ→ℝ}(h:BoundedLip F)(x:ℝ):Continuous (fun j:ℝ=>F j x):=
 h.cont.comp (f:=fun j:ℝ=>(j,x)) (continuous_id.prodMk continuous_const)
lemma data_cts{k x:ℝ}(h:OpenBox k x):ContinuousAt (fun j=>normal j x) k ∧ ContinuousAt (fun j=>source j x) k:=by
  have p:Continuous (fun j:ℝ=>(j,x)):=continuous_id.prodMk continuous_const
  have f:Continuous (fun j:ℝ=>freq j x):=freqC.comp p
  have rzC:Continuous (fun j:ℝ=>rz j x):=slice (F:=rz) rz_lip x
  have rpC:Continuous (fun j:ℝ=>rp j x):=slice (F:=rp) rp_lip x
  have n:Continuous (fun j:ℝ=>j^2*(2*freq j x*(-3+x*rz j x-j))):=by fun_prop
  have d:Continuous (fun j:ℝ=>2*(freq j x)^2*(j-(-3+x*rp j x))):=by fun_prop
  constructor
  · apply n.continuousAt.congr_of_eventuallyEq
    filter_upwards[k_around h] with j b;unfold normal;rw[zero_factor b.box]
  · apply d.continuousAt.congr_of_eventuallyEq
    filter_upwards[k_around h] with j b using pole_factor b.box
lemma transverse_blowup{x:ℝ}(r:|x|<poleArc.r)(h:OpenBox (poleArc.k x) x)(N:normal (poleArc.k x) x≠0):
 Tendsto (fun j:ℝ=>‖green j x‖) (𝓝[≠](poleArc.k x)) atTop:=by
  let k:=poleArc.k x
  have z:source k x=0:=(pole_iff h.box).2 (poleArc.fixed x r)
  have b:∀ᶠ j in 𝓝[≠]k,OpenBox j x:=(k_around h).filter_mono nhdsWithin_le_nhds
  have d:Tendsto (fun j=>source j x) (𝓝[≠]k) (𝓝[≠](0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr;constructor
    · rw[←z];exact (data_cts h).2.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards[b,self_mem_nhdsWithin (s:=({k}ᶜ:Set ℝ))] with j hj ne
      change source j x≠0;intro q;exact ne (poleArc.unique x r j ((pole_iff hj.box).1 q))
  have v:Tendsto (fun j=>‖(source j x)⁻¹‖) (𝓝[≠]k) atTop:=tendsto_norm_inv_nhdsNE_zero_atTop.comp d
  have n:Tendsto (fun j=>‖normal j x‖) (𝓝[≠]k) (𝓝 ‖normal k x‖):=(data_cts h).1.norm.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [green_eq,div_eq_mul_inv,norm_mul] using n.pos_mul_atTop (norm_pos_iff.mpr N) v
theorem unbounded_pole_arc:∀ᶠ x in 𝓝[<](0:ℝ),Tendsto (fun j:ℝ=>‖green j x‖) (𝓝[≠](poleArc.k x)) atTop:=by
  filter_upwards[near poleArc rp_lip (tangents.1.trans tangents.2)] with x h
  have z:source (poleArc.k x) x=0:=(pole_iff h.1.box).2 (poleArc.fixed x h.2.1)
  have b:=nzB h.2.2.2.1 h.2.2.2.2
  have a:A (freq (poleArc.k x) x) (poleArc.k x)≠0:=fun q=>b (by rw[show B (freq (poleArc.k x) x) (poleArc.k x)=_ from sub_eq_zero.mp z,q,mul_zero])
  apply transverse_blowup h.2.1 h.1
  exact mul_ne_zero (pow_ne_zero 2 (show poleArc.k x≠0 by linarith [h.2.2.1])) a
theorem actual_zero_arc:∀ᶠ x in 𝓝[<](0:ℝ),green (zeroArc.k x) x=0 ∧ source (zeroArc.k x) x≠0:=by
  filter_upwards[near zeroArc rz_lip tangents.1] with x h
  have z:= (zero_iff h.1.box).2 (zeroArc.fixed x h.2.1)
  have b:=nzB h.2.2.2.1 h.2.2.2.2
  simp only [green_eq,normal,source,z,mul_zero,zero_div,sub_zero,true_and];exact b
end AdS4CFT3.Planar.Hor.Arcs
