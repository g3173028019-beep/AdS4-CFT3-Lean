import AdS4CFT3.ThermalHairPolarStaticCurrentConservation

/-!
# Horizon and BF boundary limits of the genuine zero-frequency current

The regular future tip has zero static flux. The finite BF logarithmic
source requires two strong traces: the finite response remainder and the
normal remainder multiplied by the logarithm. Using both retains the
finite scalar source-response antisymmetry. Curvature and scalar-gradient
falloff separate the cross terms; ultimately the true static source
space is isotropic for the renormalized canonical pairing.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Set Filter Complex
open scoped Topology

structure Horizon (R : ℝ) (d s Z p b : ℝ→ℂ) (D k P B : ℂ) : Prop where
  lapse : Tendsto d (𝓝[>]R) (𝓝 D)
  speed : Tendsto s (𝓝[>]R) (𝓝 0)
  redshift : Tendsto Z (𝓝[>]R) (𝓝 k)
  profile : Tendsto p (𝓝[>]R) (𝓝 P)
  force : Tendsto b (𝓝[>]R) (𝓝 B)
  rank : k≠0

structure Tip (R : ℝ) (u : ℝ→State) (C V : ℂ) : Prop where
  lapse : Tendsto (fun r=>(u r).lapse) (𝓝[>]R) (𝓝 0)
  area : Tendsto (fun r=>(u r).area) (𝓝[>]R) (𝓝 C)
  matter : Tendsto (fun r=>(u r).matter) (𝓝[>]R) (𝓝 V)
  normal : Tendsto (fun r=>(u r).normal) (𝓝[>]R) (𝓝 0)

theorem alt_tendsto {ι : Type*} {f : Filter ι} {u v x y : ι→ℂ} {a b c d : ℂ}
    (U : Tendsto u f (𝓝 a)) (V : Tendsto v f (𝓝 b)) (X : Tendsto x f (𝓝 c)) (Y : Tendsto y f (𝓝 d)) :
    Tendsto (fun r=>alt (u r) (v r) (x r) (y r)) f (𝓝 (alt a b c d)):=(U.mul Y).sub (V.mul X)

theorem horizon_current_zero {R : ℝ} (rp : 0<R) {d s Z p b : ℝ→ℂ} {D k P B : ℂ}
    (G : Horizon R d s Z p b D k P B) {u v : ℝ→State} {C V c w : ℂ}
    (U : Tip R u C V) (T : Tip R v c w) (γ lam : ℂ) :
    Tendsto (formCurve d s Z p b γ lam u v) (𝓝[>]R) (𝓝 0):=by
  have r:Tendsto (fun t : ℝ=>(t:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=(continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have rn:(R:ℂ)≠0:=ofReal_ne_zero.mpr rp.ne'
  have a:Tendsto (fun t=>areaCoeff (d t) (s t) (Z t) lam) (𝓝[>]R) (𝓝 0):=by
    have A:=((G.lapse.mul G.speed).mul_const (lam+2)).div G.redshift G.rank
    change Tendsto (fun t=>d t*s t*(lam+2)/Z t) (𝓝[>]R) (𝓝 (D*0*(lam+2)/k)) at A
    simpa only [areaCoeff,mul_zero,zero_mul,zero_div] using A
  have n:Tendsto (fun t=>metricNormalCoeff (s t) (Z t) (p t) γ) (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun t=>2*γ*(s t*p t)/Z t) (𝓝[>]R) (𝓝 0) by
      have A:=((G.speed.mul G.profile).const_mul (2*γ)).div G.redshift G.rank
      change Tendsto (fun t=>2*γ*(s t*p t)/Z t) (𝓝[>]R) (𝓝 (2*γ*(0*P)/k)) at A
      simpa only [zero_mul,mul_zero,zero_div] using A).congr'
    filter_upwards with t;dsimp [metricNormalCoeff];ring
  have m:Tendsto (fun t : ℝ=>metricMatterCoeff t (d t) (s t) (Z t) (p t) (b t) γ) (𝓝[>]R) (𝓝 0):=by
    have A:=((((r.pow 2).mul G.speed).const_mul (2*γ)).div G.redshift G.rank).mul
      (((G.profile.mul G.redshift).sub (G.lapse.mul G.force)).add ((((G.speed.mul G.profile).const_mul 2)).div r rn))
    apply (show Tendsto (fun t : ℝ=>2*γ*((t:ℂ)^2*s t)/Z t*(p t*Z t-d t*b t+2*(s t*p t)/t)) (𝓝[>]R) (𝓝 0) by simpa using A).congr'
    filter_upwards with t;dsimp [metricMatterCoeff];ring
  have E:=(a.mul (alt_tendsto U.lapse U.area T.lapse T.area)).add
    (m.mul (alt_tendsto U.lapse U.matter T.lapse T.matter))
  have F:=E.add (n.mul (alt_tendsto U.lapse U.normal T.lapse T.normal))
  have J:=F.add ((alt_tendsto U.matter U.normal T.matter T.normal).const_mul (2*γ))
  change Tendsto (fun t : ℝ=>physicalForm t (d t) (s t) (Z t) (p t) (b t) γ lam (u t) (v t)) (𝓝[>]R) (𝓝 0)
  simpa [physicalForm,symplectic,alt] using J

structure Falloff (d s Z p b : ℝ→ℂ) : Prop where
  lapse : Tendsto d atTop (𝓝 1)
  speed : Tendsto (fun r : ℝ=>s r/(r:ℂ)^2) atTop (𝓝 1)
  redshift : Tendsto (fun r : ℝ=>Z r/(r:ℂ)) atTop (𝓝 2)
  gradient : Tendsto (fun r : ℝ=>(r:ℂ)^2*p r) atTop (𝓝 0)
  force : Tendsto (fun r : ℝ=>(r:ℂ)*b r) atTop (𝓝 0)

structure MetricUV (u : ℝ→State) (m h : ℂ) : Prop where
  size : Tendsto (fun r=>(u r).area) atTop (𝓝 m)
  lapse : Tendsto (fun r : ℝ=>(r:ℂ)*(u r).lapse) atTop (𝓝 h)
  matter : Tendsto (fun r : ℝ=>(r:ℂ)*(u r).matter) atTop (𝓝 0)
  normal : Tendsto (fun r : ℝ=>(u r).normal/(r:ℂ)^2) atTop (𝓝 0)

structure LogScale (L W : ℝ→ℂ) : Prop where
  log_ne : ∀ᶠ r in atTop,L r≠0
  log_inv : Tendsto (fun r=>(L r)⁻¹) atTop (𝓝 0)
  squared : ∀ᶠ r : ℝ in atTop,(W r)^2=(r:ℂ)^3

def scalarX (W : ℝ→ℂ) (u : ℝ→State) (r : ℝ):=W r*(u r).matter
def scalarN (W s : ℝ→ℂ) (u : ℝ→State) (r : ℝ):=W r*((3/2)*(u r).matter+(u r).normal/((r:ℂ)*s r))

structure BFTrace (L W s : ℝ→ℂ) (u : ℝ→State) (a b : ℂ) : Prop where
  finite : Tendsto (fun r=>scalarX W u r-L r*a) atTop (𝓝 b)
  strong : Tendsto (fun r=>L r*(scalarN W s u r-a)) atTop (𝓝 0)

theorem BFTrace.scaled {L W s : ℝ→ℂ} {u : ℝ→State} {a b : ℂ} (H : BFTrace L W s u a b) (G : LogScale L W) :
    Tendsto (fun r=>scalarX W u r/L r) atTop (𝓝 a):=by
  apply (show Tendsto (fun r=>(scalarX W u r-L r*a)*(L r)⁻¹+a) atTop (𝓝 a) by
    simpa using ((H.finite.mul G.log_inv).add (tendsto_const_nhds (x:=a)))).congr'
  filter_upwards [G.log_ne] with r h;field_simp [h] <;> ring

theorem BFTrace.canonical_limit {L W s : ℝ→ℂ} {u v : ℝ→State} {a b c d : ℂ}
    (H : BFTrace L W s u a b) (J : BFTrace L W s v c d) (G : LogScale L W) :
    Tendsto (fun r=>scalarX W u r*scalarN W s v r-scalarN W s u r*scalarX W v r) atTop (𝓝 (b*c-a*d)):=by
  have A:=((H.finite.mul_const c).sub (J.finite.const_mul a)).add
    (((H.scaled G).mul J.strong).sub (H.strong.mul (J.scaled G)))
  apply (show Tendsto (fun r=>(scalarX W u r-L r*a)*c-a*(scalarX W v r-L r*c)+
    (scalarX W u r/L r*(L r*(scalarN W s v r-c))-(L r*(scalarN W s u r-a))*(scalarX W v r/L r))) atTop (𝓝 (b*c-a*d)) by
    simpa only [mul_zero,zero_mul,sub_zero,add_zero] using A).congr'
  filter_upwards [G.log_ne] with r h;field_simp [h] <;> ring

theorem scalar_pair_limit {d s Z p b L W : ℝ→ℂ} (G : Falloff d s Z p b) (S : LogScale L W)
    {u v : ℝ→State} {a b₁ c d₁ : ℂ} (U : BFTrace L W s u a b₁) (V : BFTrace L W s v c d₁) :
    Tendsto (fun r=>alt (u r).matter (u r).normal (v r).matter (v r).normal) atTop (𝓝 (b₁*c-a*d₁)):=by
  have h:∀ᶠ r in atTop,s r/(r:ℂ)^2≠0:=G.speed.eventually_ne one_ne_zero
  have n:∀ᶠ r : ℝ in atTop,(r:ℂ)≠0:=(eventually_ne_atTop (0:ℝ)).mono (fun _ h=>ofReal_ne_zero.mpr h)
  apply (show Tendsto (fun r=>s r/(r:ℂ)^2*(scalarX W u r*scalarN W s v r-scalarN W s u r*scalarX W v r))
    atTop (𝓝 (b₁*c-a*d₁)) by simpa only [one_mul] using G.speed.mul (U.canonical_limit V S)).congr'
  filter_upwards [h,n,S.squared] with r hn rn sq
  have sn:s r≠0:=fun q=>hn (by simp [q])
  dsimp [scalarX,scalarN,alt];field_simp [rn,sn] <;> rw [←sq] <;> ring

end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
