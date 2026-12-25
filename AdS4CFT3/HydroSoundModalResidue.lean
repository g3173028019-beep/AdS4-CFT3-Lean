import AdS4CFT3.HydroSoundSources
/-! # Exact spectral residues in physically driven longitudinal correlators
Take a true frequency limit of the two individually integrated radial fields
before taking a hydrodynamic limit. The regular spectator and local source
contact cannot change the residue of the sound pole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 575000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Sound
open Double (freq)
lemma wt{a:ℝ}(ha:a<3){p:E}(u:IsUnit (S ha p)):Tendsto (fun s=>W ha (freq p s) 0) (𝓝 p.2) (𝓝 (W ha p 0)):=by
 have ft:= (Double.fv p).continuousAt.tendsto
 have j:=(Double.normalA ha u).continuousAt.tendsto.comp ft
 have z:=(Double.sourceA ha u).continuousAt.tendsto.comp ft
 rw[W0 ha u]
 apply ((j.const_mul (K a p.1)).sub (z.const_mul (beta a p*K a p.1+mix a p.1))).congr'
 filter_upwards[ft.eventually (Double.local_unit ha u)] with s un
 exact (W0 ha un).symm
lemma evt{a:ℝ}(ha:a<3){p:E}(u:IsUnit (S ha p)):Tendsto (fun s=>ev ha (freq p s)) (𝓝 p.2) (𝓝 (ev ha p)):=by
 have ft:=(Double.fv p).continuousAt.tendsto
 have j:=(Double.normalA ha u).continuousAt.tendsto.comp ft
 have z:=(Double.sourceA ha u).continuousAt.tendsto.comp ft
 have st:Tendsto (fun s:ℂ=>s) (𝓝 p.2) (𝓝 p.2):=tendsto_id
 exact ((((st.pow 2).add_const (K a p.1/2)).mul z).sub (j.const_mul (beta a p)))
theorem frequency_residue{a:ℝ}(ha:a<3){p:E}{g:ℂ}(u:IsUnit (S ha p))(o:IsUnit (S ha (Double.other a p)))
 (eq0:ev ha p=0)(regular:ev ha (Double.other a p)≠0)(gn:g≠0)(ds:HasDerivAt (fun s=>ev ha (freq p s)) g p.2):
 (∀ᶠs in 𝓝[≠]p.2,IsUnit (S ha (freq p s)) ∧ IsUnit (S ha (Double.other a (freq p s))) ∧ ev ha (freq p s)≠0 ∧ ev ha (Double.other a (freq p s))≠0) ∧
 Tendsto (fun s=>(s-p.2)*mode ha (freq p s)) (𝓝[≠]p.2) (𝓝 (W ha p 0/g)) ∧
 Tendsto (fun s=>(s-p.2)*mode ha (Double.other a (freq p s))) (𝓝[≠]p.2) (𝓝 0):=by
 have den:Tendsto (fun s=>ev ha (freq p s)/(s-p.2)) (𝓝[≠]p.2) (𝓝 g):=by
  apply (hasDerivAt_iff_tendsto_slope.mp ds).congr';apply Eventually.of_forall;intro s
  rw[slope_def_module];simp only[Double.fe,eq0,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm]
 have ne:∀ᶠs in 𝓝[≠]p.2,ev ha (freq p s)≠0:=(den.eventually_ne gn).mono (fun _ nz z=>nz (by rw[z,zero_div]))
 have wtO:=wt ha o;have etO:=evt ha o
 have sn:∀ᶠs in 𝓝 p.2,ev ha (Double.other a (freq p s))≠0:=etO.eventually_ne regular
 have ft:=(Double.fv p).continuousAt.tendsto
 have ot:=(Double.opA a p).continuousAt.tendsto.comp ft
 refine ⟨?_,?_,?_⟩
 · filter_upwards[(ft.eventually (Double.local_unit ha u)).filter_mono nhdsWithin_le_nhds,
    (ot.eventually (Double.local_unit ha o)).filter_mono nhdsWithin_le_nhds,ne,sn.filter_mono nhdsWithin_le_nhds] with s uu oo e n
   exact ⟨uu,oo,e,n⟩
 · apply (((wt ha u).mono_left nhdsWithin_le_nhds).div den gn).congr'
   filter_upwards[ne,self_mem_nhdsWithin (s:=({p.2}ᶜ:Set ℂ))] with s e n
   change W ha (freq p s) 0/(ev ha (freq p s)/(s-p.2))=(s-p.2)*mode ha (freq p s)
   unfold mode;field_simp[e,sub_ne_zero.mpr (show s≠p.2 from n)]
 · have zeroF:Tendsto (fun s:ℂ=>s-p.2) (𝓝 p.2) (𝓝 0):=by simpa only[id_eq,sub_self] using (tendsto_id (x:=𝓝 p.2)).sub_const p.2
   simpa only[zero_mul,Pi.div_apply,mode,freq,Double.other] using (zeroF.mul (wtO.div etO regular)).mono_left (nhdsWithin_le_nhds (s:=({p.2}ᶜ:Set ℂ)))
def weights(a:ℝ)(ν:ℂ)(p v:E):E:=
 (-(4*K a p.1)/(3*gap a p)*lin (cplus a p) ν v,cminus a p*lin (cplus a p) ν v/(ν*gap a p))
private def regularW(a:ℝ)(ν:ℂ)(p v:E):E:=
 (4*K a p.1/(3*gap a p)*lin (cminus a p) ν v,-cplus a p*lin (cminus a p) ν v/(ν*gap a p))
lemma split{a:ℝ}(ha:a<3)(ν:ℂ)(p v:E):
 (drive ha ν p v).1=(weights a ν p v).1*mode ha p+(regularW a ν p v).1*mode ha (Double.other a p) ∧
 (drive ha ν p v).2=(weights a ν p v).2*mode ha p+(regularW a ν p v).2*mode ha (Double.other a p)-(a:ℂ)*v.1/(2*ν):=by
 unfold drive weights regularW;constructor <;> dsimp only <;> ring
theorem driven_matrix_residue{a:ℝ}(ha:a<3)(ν:ℂ){p:E}{g:ℂ}(u:IsUnit (S ha p))(o:IsUnit (S ha (Double.other a p)))
 (eq0:ev ha p=0)(regular:ev ha (Double.other a p)≠0)(gn:g≠0)(ds:HasDerivAt (fun s=>ev ha (freq p s)) g p.2)(v:E):
 Tendsto (fun s=>(s-p.2) • drive ha ν (freq p s) v) (𝓝[≠]p.2) (𝓝 ((W ha p 0/g) • weights a ν p v)):=by
 obtain ⟨_,plus,minus⟩:=frequency_residue ha u o eq0 regular gn ds
 have zeroF:Tendsto (fun s:ℂ=>s-p.2) (𝓝[≠]p.2) (𝓝 0):=by simpa only[id_eq,sub_self] using ((tendsto_id (x:=𝓝 p.2)).sub_const p.2).mono_left (nhdsWithin_le_nhds (s:=({p.2}ᶜ:Set ℂ)))
 apply Filter.Tendsto.prodMk_nhds
 · change Tendsto (fun s:ℂ=>(s-p.2)*(drive ha ν (freq p s) v).1) _ (𝓝 ((W ha p 0/g)*(weights a ν p v).1))
   have m:=(plus.mul_const (weights a ν p v).1).add (minus.mul_const (regularW a ν p v).1)
   rw[zero_mul,add_zero] at m
   apply m.congr';apply Eventually.of_forall;intro s;dsimp only;rw[(split ha ν (freq p s) v).1];change _=(s-p.2)*((weights a ν p v).1*_+(regularW a ν p v).1*_);ring
 · change Tendsto (fun s:ℂ=>(s-p.2)*(drive ha ν (freq p s) v).2) _ (𝓝 ((W ha p 0/g)*(weights a ν p v).2))
   have m:=((plus.mul_const (weights a ν p v).2).add (minus.mul_const (regularW a ν p v).2)).sub (zeroF.mul_const ((a:ℂ)*v.1/(2*ν)))
   rw[zero_mul,add_zero,zero_mul,sub_zero] at m
   apply m.congr';apply Eventually.of_forall;intro s;dsimp only;rw[(split ha ν (freq p s) v).2]
   change _=(s-p.2)*((weights a ν p v).2*_+(regularW a ν p v).2*_-_);ring
end AdS4CFT3.Planar.Hydro.Sound
