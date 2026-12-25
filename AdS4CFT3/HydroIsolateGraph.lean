import AdS4CFT3.HydroImplicitCoordinate
/-! # Transporting simple limiting directions through the physical blow-up
If a known branch really is a zero of the full source, and its direction
is simple in the limiting polynomial, no other nearby slope can share that
direction. All frequency variables, not their formal jets, are compared. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 440000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Graph
def line(z:ℂ)(w:E):E:=(w.1,w.1*(z+w.2))
def form(H:E→ℂ→ℂ)(z:ℂ)(w:E):=H (line z w) (z+w.2)
def ray(b:ℂ→ℂ)(x:ℂ):E:=(x,x*b x)
def translate(z:ℂ)(w:E):E:=(w.1,w.2-z)
def graph(w:E):E:=(w.1,w.1*w.2)
lemma rayT{b:ℂ→ℂ}{z:ℂ}(t:Tendsto b (𝓝 0) (𝓝 z)):Tendsto (ray b) (𝓝 0) (𝓝 0):=by
 have f:Tendsto (fun x:ℂ=>x*b x) (𝓝 0) (𝓝 0):=by simpa only[id_eq,zero_mul] using (tendsto_id (x:=𝓝 (0:ℂ))).mul t
 exact tendsto_id.prodMk_nhds f
lemma shiftT(z:ℂ):Tendsto (translate z) (𝓝 ((0,z):E)) (𝓝 0):=by
 have x:Tendsto (fun w:E=>w.1) (𝓝 ((0,z):E)) (𝓝 (0:ℂ)):=continuous_fst.continuousAt.tendsto
 have y:Tendsto (fun w:E=>w.2) (𝓝 ((0,z):E)) (𝓝 z):=continuous_snd.continuousAt.tendsto
 exact x.prodMk_nhds (by simpa only[sub_self] using y.sub_const z)
lemma graphT(z:ℂ):Tendsto graph (𝓝 ((0,z):E)) (𝓝 0):=by
 have x:Tendsto (fun w:E=>w.1) (𝓝 ((0,z):E)) (𝓝 (0:ℂ)):=continuous_fst.continuousAt.tendsto
 have y:Tendsto (fun w:E=>w.2) (𝓝 ((0,z):E)) (𝓝 z):=continuous_snd.continuousAt.tendsto
 exact x.prodMk_nhds (by simpa only[zero_mul] using x.mul y)
lemma zero{H:E→ℂ→ℂ}{z:ℂ}(e:H 0 z=0):form H z 0=0:=by
 change H ((0:ℂ),0*(z+0)) (z+0)=0;rw[zero_mul,add_zero];change H (0:E) z=0;exact e
lemma pair(z:ℂ)(w:E):line z (translate z w)=graph w:=by unfold line translate graph;dsimp only;rw[add_sub_cancel]
theorem unique{H:E→ℂ→ℂ}{z:ℂ}{b:ℂ→ℂ}(fa:AnalyticAt ℂ (form H z) 0)(dn:IFT.B (form H z)≠0)(val:H 0 z=0)
 (bt:Tendsto b (𝓝 0) (𝓝 z))(hz:∀ᶠx in 𝓝 (0:ℂ),x≠0→H (ray b x) (b x)=0):
 ∀ᶠw in 𝓝 ((0,z):E),H (graph w) w.2=0 → w.1≠0 → w.2=b w.1:=by
 obtain ⟨r,_,_,_,un⟩:=IFT.implicit fa dn (zero val)
 have sT:Tendsto (fun x:ℂ=>(x,b x-z)) (𝓝 0) (𝓝 (0:E)):=tendsto_id.prodMk_nhds (by simpa only[sub_self] using bt.sub_const z)
 have defined:∀ᶠx in 𝓝 (0:ℂ),x≠0 → r x=b x-z:=by
   filter_upwards[hz,sT.eventually un] with x h e n;apply e
   change H (x,x*(z+(b x-z))) (z+(b x-z))=0;rw[add_sub_cancel];exact h n
 have x:Tendsto (fun w:E=>w.1) (𝓝 ((0,z):E)) (𝓝 (0:ℂ)):=continuous_fst.continuousAt.tendsto
 filter_upwards[(shiftT z).eventually un,x.eventually defined] with w e f hw n
 have g:form H z (translate z w)=0:=by unfold form;rw[pair];change H (graph w) (z+(w.2-z))=0;rw[add_sub_cancel];exact hw
 have v:r w.1=w.2-z:=e g;have k:=f n;linear_combination (norm:=ring) k-v
end AdS4CFT3.Planar.Hydro.Graph
