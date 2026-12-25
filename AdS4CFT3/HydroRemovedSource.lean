import AdS4CFT3.HydroIsolateGraph
import AdS4CFT3.HydroSoundSources
/-! # A simple zero of a Darboux-normalized source is removable
The incoming field is normally normalized to unit EF horizon value. Where
a Darboux representative vanishes identically, divide the actual UV trace
by its vanishing horizon normalization before asking whether it is a mode.
The limit is nonzero if the resolved source has a simple vertical zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 605000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Graph
def vgrad(H:E→ℂ→ℂ)(z:ℂ)(w:E):=fderiv ℂ (form H z) w ((0,1):E)
def atS(z x s:ℂ):E:=(x,s/x-z)
lemma atline(z:ℂ){x s:ℂ}(n:x≠0):line z (atS z x s)=(x,s):=by unfold line atS;apply Prod.ext <;> dsimp only <;> field_simp[n] <;> ring
lemma atself(z y:ℂ){x:ℂ}(n:x≠0):atS z x (x*y)=(x,y-z):=by unfold atS;apply Prod.ext <;> dsimp only <;> field_simp[n] <;> ring
theorem vertical_limit{H:E→ℂ→ℂ}{z:ℂ}{b:ℂ→ℂ}(ha:AnalyticAt ℂ (form H z) 0)(n:IFT.B (form H z)≠0)
 (bt:Tendsto b (𝓝 0) (𝓝 z))(hz:∀ᶠx in 𝓝 (0:ℂ),x≠0→H (ray b x) (b x)=0):
 ∀ᶠx in 𝓝[≠](0:ℂ),∃l:ℂ,l≠0 ∧ Tendsto (fun s:ℂ=>H (x,s) (s/x)/(s-x*b x)) (𝓝[≠](x*b x)) (𝓝 l):=by
 have vA:AnalyticAt ℂ (vgrad H z) 0:=((ContinuousLinearMap.apply ℂ ℂ ((0,1):E)).analyticAt _).comp ha.fderiv
 have vn:vgrad H z 0≠0:=n
 have t:Tendsto (fun x:ℂ=>(x,b x-z)) (𝓝 0) (𝓝 (0:E)):=tendsto_id.prodMk_nhds (by simpa only[sub_self] using bt.sub_const z)
 filter_upwards[(t.eventually ha.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
  (t.eventually (vA.continuousAt.tendsto.eventually_ne vn)).filter_mono nhdsWithin_le_nhds,
  hz.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x an vi zero qn
 have xn:x≠0:=qn;let s0:=x*b x;let w:E:=(x,b x-z)
 have atp:atS z x s0=w:=atself z _ xn
 have fd:HasDerivAt (atS z x) ((0,1/x):E) s0:=(hasDerivAt_const _ _).prodMk (((hasDerivAt_id' _).div_const x).sub_const z)
 have raw:HasFDerivAt (form H z) (fderiv ℂ (form H z) w) w:=an.differentiableAt.hasFDerivAt
 rw[←atp] at raw
 have rd:HasDerivAt (fun s=>form H z (atS z x s)) (vgrad H z w/x) s0:=by
   apply (raw.comp_hasDerivAt (f:=atS z x) s0 fd).congr_deriv;rw[atp]
   have eq:((0,1/x):E)=(1/x) • ((0,1):E):=by apply Prod.ext <;> simp
   rw[eq,map_smul];change (1/x)*vgrad H z w=_;ring
 have funcs:(fun s=>form H z (atS z x s))=(fun s=>H (x,s) (s/x)):=by
   funext s;unfold form;rw[atline z xn];change H (x,s) (z+(s/x-z))=_;rw[add_sub_cancel]
 rw[funcs] at rd
 have z0:H (x,s0) (s0/x)=0:=by change H (x,x*b x) (x*b x/x)=0;rw[mul_div_cancel_left₀ _ xn];exact zero xn
 refine ⟨vgrad H z w/x,div_ne_zero vi xn,?_⟩
 apply (hasDerivAt_iff_tendsto_slope.mp rd).congr';apply Eventually.of_forall;intro s;rw[slope_def_module]
 change (s-s0)⁻¹ • (H (x,s) (s/x)-H (x,s0) (s0/x))=H (x,s) (s/x)/(s-s0)
 rw[z0,sub_zero,smul_eq_mul];simp only[div_eq_mul_inv];ring
theorem multiply{f A:E→ℂ}{H:E→ℂ→ℂ}{z:ℂ}{b:ℂ→ℂ}(m:ℕ)(fa:AnalyticAt ℂ (form H z) 0)(n:IFT.B (form H z)≠0)
 (aa:AnalyticAt ℂ A 0)(nz:A 0≠0)(bt:Tendsto b (𝓝 0) (𝓝 z))(hz:∀ᶠx in 𝓝 (0:ℂ),x≠0→H (ray b x) (b x)=0)
 (eq:∀ᶠp in 𝓝 (0:E),p.1≠0 → f p=p.1^m*A p*H p (p.2/p.1)):
 ∀ᶠx in 𝓝[≠](0:ℂ),∃l:ℂ,l≠0 ∧ Tendsto (fun s:ℂ=>f (x,s)/(s-x*b x)) (𝓝[≠](x*b x)) (𝓝 l):=by
 have t:=rayT bt
 filter_upwards[vertical_limit fa n bt hz,(t.eventually eq.eventually_nhds).filter_mono nhdsWithin_le_nhds,
  (t.eventually aa.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,(t.eventually (aa.continuousAt.tendsto.eventually_ne nz)).filter_mono nhdsWithin_le_nhds,
  self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x mode ne ar positive nf
 obtain ⟨l,ln,lim⟩:=mode;have xn:x≠0:=nf;let s0:=x*b x
 have ft:Tendsto (fun s:ℂ=>(x,s)) (𝓝 s0) (𝓝 (ray b x)):=tendsto_const_nhds.prodMk_nhds tendsto_id
 have ca:Tendsto (fun s:ℂ=>A (x,s)) (𝓝[≠]s0) (𝓝 (A (ray b x))):=(ar.continuousAt.tendsto.comp ft).mono_left nhdsWithin_le_nhds
 refine ⟨x^m*A (ray b x)*l,mul_ne_zero (mul_ne_zero (pow_ne_zero m xn) positive) ln,?_⟩
 apply ((ca.const_mul (x^m)).mul lim).congr'
 filter_upwards[(ft.eventually ne).filter_mono nhdsWithin_le_nhds] with s se
 change (x^m*A (x,s))*(H (x,s) (s/x)/(s-s0))=f (x,s)/(s-s0)
 rw[se xn];ring
theorem unit_horizon{a:ℝ}(ha:a<3){p:E}{l:ℂ}(nonzero:l≠0)(kc:K a p.1+mix a p.1≠0)(sp:p.2= -Sound.beta a p)
 (lim:Tendsto (fun s:ℂ=>Sound.ev ha (Double.freq p s)/(s-p.2)) (𝓝[≠]p.2) (𝓝 l)):
 ∃v:ℂ,v≠0 ∧ Tendsto (fun s:ℂ=>Sound.ev ha (Double.freq p s)/Sound.W ha (Double.freq p s) 1) (𝓝[≠]p.2) (𝓝 v):=by
 refine ⟨-l/(K a p.1+mix a p.1),div_ne_zero (neg_ne_zero.mpr nonzero) kc,?_⟩
 apply (lim.neg.div_const (K a p.1+mix a p.1)).congr'
 apply Eventually.of_forall;intro s;dsimp only;rw[Sound.horizon]
 change -(Sound.ev ha (Double.freq p s)/(s-p.2))/(K a p.1+mix a p.1)=Sound.ev ha (Double.freq p s)/(-(s+Sound.beta a p)*(K a p.1+mix a p.1))
 rw[sp,sub_neg_eq_add];simp only[div_eq_mul_inv,mul_inv_rev,inv_neg];ring
end AdS4CFT3.Planar.Hydro.Graph
