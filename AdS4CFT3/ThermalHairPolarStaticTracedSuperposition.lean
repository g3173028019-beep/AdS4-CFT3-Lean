import AdS4CFT3.ThermalHairPolarStaticPhysicalDirichletExclusion

/-!
# Linear superposition of complete physical static polar packets

The actual four-field EKG equations, regular endpoint values, metric
and scalar traces are linear simultaneously. A static response pencil
can therefore use two regular physical columns without an additional
realization axiom. The source condition and positivity arguments are
applied to the actual superposed wave, not to isolated abstract
boundary coefficients.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Set Filter Complex
open scoped Topology

def combine (c v : ℂ) (u w : State):State:=
  ⟨c*u.lapse+v*w.lapse,c*u.area+v*w.area,c*u.matter+v*w.matter,c*u.normal+v*w.normal⟩
def blend (c v : ℂ) (u w : ℝ→State) (r : ℝ):=combine c v (u r) (w r)

theorem velocity_combine (r d s Z p b M γ lam c v : ℂ) (u w : State) :
    evolution r d s Z p b M γ lam (combine c v u w)=
      combine c v (evolution r d s Z p b M γ lam u) (evolution r d s Z p b M γ lam w):=by
  dsimp [evolution,areaVelocity,combine]
  congr 1 <;> ring

theorem Solution.combine {R : ℝ} {d s Z p b M : ℝ→ℂ} {γ lam : ℂ}
    {u w : ℝ→State} (U : Solution R d s Z p b M γ lam u) (W : Solution R d s Z p b M γ lam w)
    (c v : ℂ) : Solution R d s Z p b M γ lam (blend c v u w):=by
  intro r h
  have a:=U r h;have b':=W r h
  dsimp only [blend]
  rw [velocity_combine]
  exact ⟨(a.lapse.const_mul c).fun_add (b'.lapse.const_mul v),
    (a.area.const_mul c).fun_add (b'.area.const_mul v),
    (a.matter.const_mul c).fun_add (b'.matter.const_mul v),
    (a.normal.const_mul c).fun_add (b'.normal.const_mul v)⟩

theorem Tip.combine {R : ℝ} {u w : ℝ→State} {C V D W₀ : ℂ}
    (U : Tip R u C V) (W : Tip R w D W₀) (c v : ℂ):
    Tip R (blend c v u w) (c*C+v*D) (c*V+v*W₀):=by
  refine ⟨?_,(U.area.const_mul c).add (W.area.const_mul v),(U.matter.const_mul c).add (W.matter.const_mul v),?_⟩
  · simpa [blend,StaticCore.combine] using (U.lapse.const_mul c).add (W.lapse.const_mul v)
  · simpa [blend,StaticCore.combine] using (U.normal.const_mul c).add (W.normal.const_mul v)

theorem MetricUV.combine {u w : ℝ→State} {m h n k : ℂ}
    (U : MetricUV u m h) (W : MetricUV w n k) (c v : ℂ):
    MetricUV (blend c v u w) (c*m+v*n) (c*h+v*k):=by
  refine ⟨(U.size.const_mul c).add (W.size.const_mul v),?_,?_,?_⟩
  · apply ((U.lapse.const_mul c).add (W.lapse.const_mul v)).congr'
    filter_upwards with r;dsimp [blend,StaticCore.combine];ring
  · apply (show Tendsto (fun r : ℝ=>c*((r:ℂ)*(u r).matter)+v*((r:ℂ)*(w r).matter)) atTop (𝓝 0) by
      simpa using (U.matter.const_mul c).add (W.matter.const_mul v)).congr'
    filter_upwards with r;dsimp [blend,StaticCore.combine];ring
  · apply (show Tendsto (fun r : ℝ=>c*((u r).normal/(r:ℂ)^2)+v*((w r).normal/(r:ℂ)^2)) atTop (𝓝 0) by
      simpa using (U.normal.const_mul c).add (W.normal.const_mul v)).congr'
    filter_upwards with r;dsimp [blend,StaticCore.combine];ring

theorem BFTrace.combine {L W s : ℝ→ℂ} {u w : ℝ→State} {a b c d : ℂ}
    (U : BFTrace L W s u a b) (V : BFTrace L W s w c d) (x y : ℂ):
    BFTrace L W s (blend x y u w) (x*a+y*c) (x*b+y*d):=by
  constructor
  · apply ((U.finite.const_mul x).add (V.finite.const_mul y)).congr'
    filter_upwards with r;dsimp [blend,StaticCore.combine,scalarX];ring
  · apply (show Tendsto (fun r=>x*(L r*(scalarN W s u r-a))+y*(L r*(scalarN W s w r-c))) atTop (𝓝 0) by
      simpa using (U.strong.const_mul x).add (V.strong.const_mul y)).congr'
    filter_upwards with r;dsimp [blend,StaticCore.combine,scalarN];ring

structure Packet (R : ℝ) (d s Z p b M L W : ℝ→ℂ) (γ lam : ℂ)
    (C V m h a β : ℂ) (u : ℝ→State) : Prop where
  radial : Solution R d s Z p b M γ lam u
  tip : Tip R u C V
  metric : MetricUV u m h
  scalar : BFTrace L W s u a β

theorem Packet.combine {R : ℝ} {d s Z p b M L W : ℝ→ℂ} {γ lam : ℂ} {u w : ℝ→State}
    {C V m h a β C' V' m' h' a' β' : ℂ}
    (U : Packet R d s Z p b M L W γ lam C V m h a β u)
    (T : Packet R d s Z p b M L W γ lam C' V' m' h' a' β' w) (x y : ℂ):
    Packet R d s Z p b M L W γ lam (x*C+y*C') (x*V+y*V') (x*m+y*m') (x*h+y*h')
      (x*a+y*a') (x*β+y*β') (blend x y u w):=
  ⟨U.radial.combine T.radial x y,U.tip.combine T.tip x y,U.metric.combine T.metric x y,U.scalar.combine T.scalar x y⟩

theorem nontrivial_tip {R : ℝ} {u : ℝ→State} {C V : ℂ}
    (U : Tip R u C V) (zero : ∀r>R,(u r).lapse=0 ∧ (u r).area=0 ∧ (u r).matter=0 ∧ (u r).normal=0):
    C=0 ∧ V=0:=by
  have ok:∀ᶠ r in 𝓝[>]R,r∈Ioi R:=self_mem_nhdsWithin
  exact ⟨tendsto_nhds_unique U.area (tendsto_const_nhds.congr' (ok.mono (fun r h=>(zero r h).2.1.symm))),
    tendsto_nhds_unique U.matter (tendsto_const_nhds.congr' (ok.mono (fun r h=>(zero r h).2.2.1.symm)))⟩

#print axioms Packet.combine
#print axioms nontrivial_tip
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
