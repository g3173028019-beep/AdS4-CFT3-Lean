import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
/-! # Convergence of genuine supergradients from two-sided physical values
Only pointwise convergence at fixed couplings is required. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Filter Set
open scoped Topology
theorem slope_probe {U:Set ℝ}(O:IsOpen U){x d:ℝ}(hx:x∈U){g:ℝ→ℝ}(D:HasDerivAt g d x)
    {F:ℕ→ℝ→ℝ}{r:ℕ→ℝ}(values:∀y∈U,Tendsto (fun n=>F n y) atTop (𝓝 (g y)))
    (super:∀y∈U,∀ᶠ n:ℕ in atTop,F n y≤F n x+r n*(y-x)):
    Tendsto r atTop (𝓝 d):=by
  apply Metric.tendsto_nhds.mpr;intro ε he;have ep:0<ε/3:=by linarith
  have G:=hasDerivAt_iff_tendsto_slope.mp D
  have left:Tendsto (slope g x) (𝓝[<] x) (𝓝 d):=G.mono_left (nhdsWithin_mono _ (fun y hy=>ne_of_lt (show y<x from hy)))
  have right:Tendsto (slope g x) (𝓝[>] x) (𝓝 d):=G.mono_left (nhdsWithin_mono _ (fun y hy=>ne_of_gt (show x<y from hy)))
  have localU:=O.mem_nhds hx
  have l0:∀ᶠ y in 𝓝[<] x,y<x:=self_mem_nhdsWithin
  have r0:∀ᶠ y in 𝓝[>] x,x<y:=self_mem_nhdsWithin
  have lU:∀ᶠ y in 𝓝[<] x,y∈U:=eventually_nhdsWithin_of_eventually_nhds localU
  have rU:∀ᶠ y in 𝓝[>] x,y∈U:=eventually_nhdsWithin_of_eventually_nhds localU
  obtain ⟨l,hl,hlu,hld⟩:=(l0.and (lU.and ((Metric.tendsto_nhds.mp left) (ε/3) ep))).exists
  obtain ⟨u,hu,huu,hud⟩:=(r0.and (rU.and ((Metric.tendsto_nhds.mp right) (ε/3) ep))).exists
  have lim(y:ℝ)(hy:y∈U):Tendsto (fun n=>(F n y-F n x)/(y-x)) atTop (𝓝 (slope g x y)):=by
    rw [slope_def_field];exact ((values y hy).sub (values x hx)).div_const _
  filter_upwards [super l hlu,super u huu,(Metric.tendsto_nhds.mp (lim l hlu)) (ε/3) ep,(Metric.tendsto_nhds.mp (lim u huu)) (ε/3) ep] with n L R ln un
  have sl:r n≤(F n l-F n x)/(l-x):=(le_div_iff_of_neg (sub_neg.mpr hl)).mpr (by linarith only [L])
  have su:(F n u-F n x)/(u-x)≤r n:=(div_le_iff₀ (sub_pos.mpr hu)).mpr (by linarith only [R])
  rw [Real.dist_eq,abs_lt] at hld hud ln un ⊢;constructor <;>linarith
#print axioms slope_probe
end AdS4CFT3.Twisted.FlavorCertificate
