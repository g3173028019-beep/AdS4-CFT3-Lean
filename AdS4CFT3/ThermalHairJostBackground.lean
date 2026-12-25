import AdS4CFT3.ThermalHairJostExhaustion
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The actual advanced-time Klein–Gordon pencil is Volterra-admissible

S=D F is the areal light speed and τ′=1/S. For complex frequency z
the integrating factor exp(2zτ) is nonvanishing, but need not extend
through the horizon. Its absolute value is monotone exactly in the
closed retarded half-plane. Finite bounds for the potential and a
uniform linear lower bound for p=r²S on each finite slab are derived
from the nonextremal limits, not assumed as kernel estimates.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter Real
open scoped Topology Interval

structure Background (R k U0 : ℝ) (S U τ : ℝ→ℝ) : Prop where
  radius : 0<R
  nonextreme : 0<k
  speed : ContinuousOn S (Ioi R)
  positive : ∀ x,R<x → 0<S x
  normal : Tendsto (fun x=>S x/(x-R)) (𝓝[>]R) (𝓝 k)
  potential : ContinuousOn U (Ioi R)
  tip : Tendsto U (𝓝[>]R) (𝓝 U0)
  clock : ∀ x,R<x → HasDerivAt τ (S x)⁻¹ x

def phase (z : ℂ) (τ : ℝ→ℝ) (x : ℝ) := Complex.exp (2*z*(τ x:ℂ))
def load (z : ℂ) (U : ℝ→ℝ) (x : ℝ) := (U x:ℂ)-2*z*(x:ℂ)
def principal (S : ℝ→ℝ) (x : ℝ) := x^2*S x
def tipFill {E : Type*} (R : ℝ) (a : E) (f : ℝ→E) (x : ℝ) := if x=R then a else f x

lemma tipFill_cont {E : Type*} [TopologicalSpace E] {R : ℝ} {a : E} {f : ℝ→E}
    (T : Tendsto f (𝓝[>]R) (𝓝 a)) (C : ContinuousOn f (Ioi R)) : ContinuousOn (tipFill R a f) (Ici R) := by
  intro x p; rcases (show R≤x from p).eq_or_lt with e|v
  · subst x; apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto (tipFill R a f) (𝓝[>]R) (𝓝 (tipFill R a f R))
    rw [show tipFill R a f R=a by simp [tipFill] ]
    apply T.congr'; filter_upwards [self_mem_nhdsWithin] with y h using (if_neg (show R<y from h).ne').symm
  · apply ContinuousAt.continuousWithinAt
    apply (C.continuousAt (Ioi_mem_nhds v)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds v] with y h using if_neg (show R<y from h).ne'

variable {R k U0 : ℝ} {S U τ : ℝ→ℝ} {z : ℂ}

lemma Background.phase_jet (G : Background R k U0 S U τ) {x : ℝ} (e : R<x) :
    HasDerivAt (phase z τ) (phase z τ x*(2*z*(S x:ℂ)⁻¹)) x := by
  apply (((G.clock x e).ofReal_comp.const_mul (2*z)).cexp).congr_deriv
  simp only [phase,Complex.ofReal_inv]

lemma Background.clock_mono (G : Background R k U0 S U τ) : MonotoneOn τ (Ioi R) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
  · exact fun x e=>(G.clock x e).continuousAt.continuousWithinAt
  · exact fun x e=>(G.clock x (interior_subset e)).differentiableAt.differentiableWithinAt
  · intro x e; rw [(G.clock x (interior_subset e)).deriv]; exact (inv_pos.mpr (G.positive x (interior_subset e))).le

lemma phase_norm (z : ℂ) (τ : ℝ→ℝ) (x : ℝ) : ‖phase z τ x‖=Real.exp ((2*z.re)*τ x) := by
  rw [phase,Complex.norm_exp]; congr 1; simp [Complex.mul_re,Complex.mul_im]

lemma Background.phase_order (G : Background R k U0 S U τ) (H : 0≤z.re) :
    MonotoneOn (fun x=>‖phase z τ x‖) (Ioi R) := by
  intro x ex y ey le; dsimp only; rw [phase_norm,phase_norm]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (G.clock_mono ex ey le) (mul_nonneg (by norm_num) H))

lemma Background.principal_normal (G : Background R k U0 S U τ) :
    Tendsto (fun x=>principal S x/(x-R)) (𝓝[>]R) (𝓝 (R^2*k)) := by
  have T:Tendsto (fun x : ℝ=>x) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [principal,mul_div_assoc] using (T.pow 2).mul G.normal

lemma Background.slab_principal (G : Background R k U0 S U τ) {b : ℝ} (j : R<b) :
    ∃ c : ℝ,0<c ∧ ∀ x∈Ioc R b,c*(x-R)≤principal S x := by
  let f (x : ℝ):=principal S x/(x-R)
  let d:=R^2*k
  have dp:0<d:=mul_pos (sq_pos_of_pos G.radius) G.nonextreme
  have F:ContinuousOn f (Ioi R):=((continuousOn_id.pow 2).mul G.speed).div (continuousOn_id.sub continuousOn_const)
    (fun _ hx=>(sub_pos.mpr (show R<_ from hx)).ne')
  have C:=tipFill_cont G.principal_normal F
  obtain ⟨y,ey,m⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr j.le) (C.mono (fun _ h=>h.1))
  refine ⟨tipFill R d f y,?_,?_⟩
  · rcases ey.1.eq_or_lt with e|t
    · subst y; simpa [tipFill] using dp
    · rw [tipFill,if_neg t.ne']; exact div_pos (mul_pos (sq_pos_of_pos (G.radius.trans t)) (G.positive y t)) (sub_pos.mpr t)
  · intro x hx
    apply (le_div_iff₀ (sub_pos.mpr hx.1)).mp
    have v:=m (show x∈Icc R b from ⟨hx.1.le,hx.2⟩)
    change tipFill R d f y≤tipFill R d f x at v
    simpa only [tipFill,if_neg hx.1.ne'] using v

lemma Background.slab_load (G : Background R k U0 S U τ) (z : ℂ) (b : ℝ) :
    ∃ M : ℝ,0≤M ∧ ∀ x∈Ioc R b,‖load z U x‖≤M := by
  have T:Tendsto (fun t : ℝ=>t) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have e:= (Complex.continuous_ofReal.continuousAt.tendsto.comp G.tip).sub
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp T).const_mul (2*z))
  have c:ContinuousOn (load z U) (Ioi R):=(Complex.continuous_ofReal.comp_continuousOn G.potential).sub
    ((Complex.continuous_ofReal.continuousOn).const_mul (2*z))
  obtain ⟨M,v,h⟩:=slab_bdd (R:=R) (b:=b) ((tipFill_cont e c).mono (fun _ q=>q.1))
  refine ⟨M,v,fun x p=>?_⟩
  exact (show tipFill R ((U0:ℂ)-2*z*(R:ℂ)) (load z U) x=load z U x from if_neg p.1.ne') ▸ h x p

theorem Background.admissible (G : Background R k U0 S U τ) (H : 0≤z.re) :
    Admissible R (phase z τ) (load z U) (principal S) := by
  intro b j; obtain ⟨c,cp,C⟩:=G.slab_principal j; obtain ⟨M,mp,B⟩:=G.slab_load z b
  have sub:Ioc R b⊆Ioi R:=fun _ h=>h.1
  refine ⟨c,M,j,cp,mp,fun x h=>(G.phase_jet h.1).continuousAt.continuousWithinAt,?_,
    ((continuousOn_id.pow 2).mul (G.speed.mono sub)),fun _ _=>Complex.exp_ne_zero _,(G.phase_order H).mono sub,B,C⟩
  exact (Complex.continuous_ofReal.comp_continuousOn (G.potential.mono sub)).sub
    (Complex.continuous_ofReal.continuousOn.const_mul (2*z))

#print axioms Background.admissible
end AdS4CFT3.Scalar.Thermal.Jost
