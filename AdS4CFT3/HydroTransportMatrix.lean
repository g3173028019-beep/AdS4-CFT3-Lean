import AdS4CFT3.HydroPoleResidue
import AdS4CFT3.HydroShearUnits
/-! # Physical charged momentum/current retarded pole and its hydrodynamic weight
With the fixed metric contact convention of HydroDrivenFields, the exact
measured 2×2 retarded source-response matrix has a nonvanishing rank-one
pole. Its normalized residue tends to vvᵀ, v=(1,ρ/(ε+p)). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 630000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Double
open Axial
def chi(a:ℝ):ℝ:=mu a/DC.enthalpy a
lemma mix0e(a:ℝ):mix a (0:ℂ)=(DC.enthalpy a:ℂ):=by unfold mix c0 DC.enthalpy DC.energy DC.pressure;push_cast;ring
lemma ratio0{a:ℝ}(h:0<a):1/nu a 0=(chi a:ℂ):=by
 unfold nu chi;change 1/(mix a 0/(mu a:ℂ))=_
 rw[mix0e];push_cast;field_simp[Complex.ofReal_ne_zero.mpr (muP h).ne'] <;> ring
lemma shapeC{a:ℝ}(h:0<a)(ha:a<3)(v:E):ContinuousAt (fun p=>shape ha p v) 0:=by
 have nuu:nu a 0≠0:=nu0 h
 have gg:gap a 0≠0:=by rw[gap0 h];exact nuu
 have gd:grad ha 0≠0:=by rw[grad0 h ha];exact one_ne_zero
 have z:ContinuousAt (fun p=>Jsrc ha p/grad ha p/gap a p) 0:=
   (((normalA ha (Sunit0 ha)).continuousAt.div (ga ha).continuousAt gd).div (gapC a).continuousAt gg)
 have n:ContinuousAt (nu a) (0:E):=(nuC a).continuousAt
 have v1:ContinuousAt (fun _:E=>v.1) (0:E):=continuousAt_const
 have v2:ContinuousAt (fun _:E=>v.2) (0:E):=continuousAt_const
 have ch:ContinuousAt (fun p:E=>nu a p*v.1+v.2) 0:=(n.mul v1).add v2
 have ce:ContinuousAt (fun p:E=>v.1+v.2/nu a p) 0:=v1.add (v2.div n nuu)
 unfold shape;exact (z.mul ch).prodMk (z.mul ce)
def applied(a:ℝ)(v:E):ℂ:=v.1+(chi a:ℂ)*v.2
def hydroProject(a:ℝ)(v:E):E:=(applied a v,(chi a:ℂ)*applied a v)
lemma tensor0{a:ℝ}(h:0<a)(ha:a<3)(v:E):shape ha 0 v=hydroProject a v:=by
 unfold shape hydroProject applied;rw[J0,grad0 h ha,gap0 h,←ratio0 h];apply Prod.ext <;> dsimp only <;> field_simp[nu0 h] <;> ring
theorem hydrodynamic_weight{a:ℝ}(h:0<a)(ha:a<3)(v:E):
 Tendsto (fun x:ℂ=>shape ha (curve h ha x) v) (𝓝 0) (𝓝 (hydroProject a v)):=by
 have ct:Tendsto (curve h ha) (𝓝 0) (𝓝 0):=curve0 h ha ▸ (curveA h ha).continuousAt.tendsto
 rw[←tensor0 h ha v];exact (shapeC h ha v).tendsto.comp ct
def admissible{a:ℝ}(ha:a<3)(p:E):Prop:=IsUnit (S ha p) ∧ IsUnit (S ha (other a p)) ∧ src ha p≠0 ∧ src ha (other a p)≠0
theorem physical_poles{a:ℝ}(h:0<a)(ha:a<3):∀ᶠx:ℂ in 𝓝[≠]0,∀q:ℂ,q^2=x→
 let p:=curve h ha x
 K a p.1=x ∧ src ha p=0 ∧ (shape ha p (1,0)).1≠0 ∧
 (∀v:E,Tendsto (fun s:ℂ=>(s-p.2) • obs ha (freq p s) v) (𝓝[≠]p.2) (𝓝 (x • shape ha p v))) ∧
 ∀ᶠs:ℂ in 𝓝[≠]p.2,let w:=freq p s
 admissible ha w ∧ (obs ha w (1,0)).2=(obs ha w (0,1)).1 ∧
 ∀v:E,metricY ha w v q 0=v.1 ∧ rx ha w v q 0=0 ∧ ry ha w v 0=v.2 ∧
 HasDerivAt (ry ha w v) (obs ha w v).2 0 ∧
 Tendsto (fun u:ℝ=> -rt ha w v u/(u:ℂ)^2-K a w.1*v.1/(u:ℂ)+(mu a:ℂ)*v.2) (𝓝[>]0) (𝓝 (obs ha w v).1):=by
 have ct:Tendsto (curve h ha) (𝓝 0) (𝓝 0):=curve0 h ha ▸ (curveA h ha).continuousAt.tendsto
 filter_upwards[(ct.eventually (collar h ha)).filter_mono nhdsWithin_le_nhds,(true_pole h ha).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x op trueP xn q qs
 let p:=curve h ha x
 have nk:K a p.1≠0:=trueP.1 ▸ (show x≠0 from xn)
 have nq:q≠0:=fun qz=>xn (show x=0 by rw[←qs,qz];norm_num)
 have sz:src ha p=0:=trueP.2.1
 refine ⟨trueP.1,sz,(rank ha op).2.2,?_,?_⟩
 · intro v;have e:=rank_one_residue h ha (p:=p) op sz nk v
   rw[show K a p.1=x from trueP.1] at e;exact e
 · filter_upwards[regular_frequencies ha op sz] with s hz
   refine ⟨hz,reciprocal h ha (freq p s) nk,?_⟩
   intro v;exact measured_matrix h ha (freq p s) v nq nk op.2.2.2.2.1 hz.2.2.1 hz.2.2.2 hz.1 hz.2.1
lemma thermoRatio{a r L G:ℝ}(h:0<a)(rP:0<r)(lP:0<L)(gP:0<G):
 (chi a/Units.scale r L)=(Units.chem a r L*r/(16*Real.pi*G))/(Units.energy a r L G+Units.press a r L G):=by
 unfold chi mu DC.enthalpy DC.energy DC.pressure Units.scale Units.energy Units.press Units.chem
 field_simp[rP.ne',lP.ne',gP.ne',Real.pi_ne_zero,show 1+a≠0 by positivity] <;> ring
end AdS4CFT3.Planar.Hydro.Double
