import AdS4CFT3.D4FluxNonuniformMonopoleBPS
import Mathlib.Analysis.ODE.ExistUnique

/-! # The split monopole shooting problem has genuine local, unique solutions

At an interior latitude the nonlinear BPS equations can be solved for
arbitrary four real shooting parameters. We embed the latitude as a
fifth variable, prove the actual vector field smooth away from the
two poles, and use Picard–Lindelöf to construct and locally identify
integral curves. This removes any suspected equator singularity;
it does not solve the two-ended, quantized-flux boundary conditions. -/
noncomputable section
namespace AdS4CFT3.D4FluxNonuniformExistence
open Set Filter Topology
open D4FluxNonuniformMonopoleBPS (Channels I j w rhsF rhsH electric pos)
abbrev Two:=Fin 2→ℝ
abbrev State:=ℝ×(Two×Two)
def vf (X:State):State:=(1,(fun i=>2*X.2.1 (j i)*X.2.1 i-2*X.1*X.2.2 i*X.2.1 i/w X.1,
    fun i=>2*(-(X.1*X.2.1 i+X.2.2 (j i)+1/2))*X.2.1 (j i)))
theorem smooth (X:State) (interior:X.1∈I):ContDiffAt ℝ 1 vf X := by
  have nz:1-X.1^2≠0:=(pos interior).ne'
  unfold vf w;fun_prop (disch:=exact nz)
def curve (f h:Channels) (x:ℝ):State:=(x,(fun i=>f i x,fun i=>h i x))
def SolvesOn (f h:Channels) (S:Set ℝ):Prop:=
  ∀i x,x∈S→HasDerivAt (f i) (rhsF f h i x) x ∧ HasDerivAt (h i) (rhsH f h i x) x
theorem pack {f h:Channels} {S:Set ℝ} (H:SolvesOn f h S) {x:ℝ} (px:x∈S):
    HasDerivAt (curve f h) (vf (curve f h x)) x := by
  apply (hasDerivAt_id' x).prodMk;apply HasDerivAt.prodMk
  · apply hasDerivAt_pi.mpr;intro i;exact (H i x px).1
  · apply hasDerivAt_pi.mpr;intro i
    have T:=(H i x px).2;simpa [curve,vf,rhsH,electric] using T
theorem local_solution (x:ℝ) (A B:Two) (interior:x∈I):
    ∃f h:Channels,(∀i,f i x=A i ∧ h i x=B i) ∧ ∃ε>0,SolvesOn f h (Ioo (x-ε) (x+ε)) := by
  have C:=smooth (x,A,B) interior
  obtain ⟨γ,init,ε,εpos,ode⟩:=C.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ x
  let S:=Ioo (x-ε) (x+ε)
  have here:x∈S:=⟨by linarith,by linarith⟩
  have dc (t:ℝ) (ht:t∈S):HasDerivAt (fun u=>(γ u).1) 1 t := (ode t ht).fst
  have clock:S.EqOn (fun t=>(γ t).1) id:=by
    apply isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo (fun t ht=>(dc t ht).differentiableAt.differentiableWithinAt)
      differentiableOn_id _ here (by simp [init])
    intro t ht;simpa [vf] using (dc t ht).deriv
  refine ⟨fun i t=>(γ t).2.1 i,fun i t=>(γ t).2.2 i,by simp [init],ε,εpos,?_⟩
  intro i t ht
  have F:=hasDerivAt_pi.mp (ode t ht).snd.fst i
  have H:=hasDerivAt_pi.mp (ode t ht).snd.snd i
  have X:(γ t).1=t:=clock ht
  constructor
  · simpa [vf,rhsF,X] using F
  · simpa [vf,rhsH,electric,X] using H
theorem same_germ {x:ℝ} (interior:x∈I) {S:Set ℝ} (S0:S∈𝓝 x)
    {f h F H:Channels} (first:SolvesOn f h S) (second:SolvesOn F H S)
    (value:curve f h x=curve F H x):curve f h=ᶠ[𝓝 x]curve F H := by
  have field:=smooth (curve f h x) interior
  obtain ⟨K,U,near,L⟩:=field.exists_lipschitzOnWith
  have hx:x∈S:=mem_of_mem_nhds S0
  have a:∀ᶠ t in 𝓝 x,curve f h t∈U:=(pack first hx).continuousAt.tendsto near
  have b:∀ᶠ t in 𝓝 x,curve F H t∈U:=(pack second hx).continuousAt.tendsto (value ▸ near)
  apply ODE_solution_unique_of_eventually (v:=fun _=>vf) (s:=fun _=>U) (K:=K)
      (Filter.Eventually.of_forall (fun _=>L)) _ _ value
  · filter_upwards [S0,a] with t ht hu;exact ⟨pack first ht,hu⟩
  · filter_upwards [S0,b] with t ht hu;exact ⟨pack second ht,hu⟩
end AdS4CFT3.D4FluxNonuniformExistence
#print axioms AdS4CFT3.D4FluxNonuniformExistence.local_solution
#print axioms AdS4CFT3.D4FluxNonuniformExistence.same_germ
