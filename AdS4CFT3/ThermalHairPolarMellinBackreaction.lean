import AdS4CFT3.ThermalHairPolarConstructiveSeed

/-!
# Building the spectral chart from actual geometric coefficient limits

The Schur redshift is Z=S′+S(log D)′, the scalar mass is the potential
Hessian, and density-normal mixing is r² φ′(log D)′−r² φ″−2r φ′.
All are filled at the tip by their true one-sided limits. The only
black-hole inputs are simple nonextremality, positive exterior radius
and lapse, and regularity of the background profiles. This theorem does
not presume that a nonzero-frequency incoming solution already exists.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

variable {R b k d₀ p₀ p₁ l B₀ U₀ : ℝ} {d s p pot mass : ℝ→ℝ}

structure HorizonLimits (R k d₀ p₀ p₁ l B₀ U₀ : ℝ) (d s p pot mass : ℝ→ℝ) : Prop where
  radius : 0<R
  gravity : 0<k
  lapseTipPos : 0<d₀
  speed : ∀r,R<r → 0<s r
  lapse : ∀r,R<r → 0<d r
  speedCont : ∀r,R<r → ContinuousAt s r
  firstCont : ∀r,R<r → ContinuousAt (deriv s) r
  lapseCont : ∀r,R<r → ContinuousAt d r
  lapseFirst : ∀r,R<r → ContinuousAt (deriv d) r
  profileCont : ∀r,R<r → ContinuousAt p r
  secondCont : ∀r,R<r → ContinuousAt (deriv p) r
  slopeCont : ∀r,R<r → ContinuousAt pot r
  massCont : ∀r,R<r → ContinuousAt mass r
  speedRatio : Tendsto (fun r=>s r/(r-R)) (𝓝[>]R) (𝓝 k)
  normalSpeed : Tendsto (deriv s) (𝓝[>]R) (𝓝 k)
  density : Tendsto (fun r=>deriv d r/d r) (𝓝[>]R) (𝓝 l)
  lapseTip : Tendsto d (𝓝[>]R) (𝓝 d₀)
  scalarTip : Tendsto p (𝓝[>]R) (𝓝 p₀)
  scalarNormal : Tendsto (deriv p) (𝓝[>]R) (𝓝 p₁)
  potentialTip : Tendsto pot (𝓝[>]R) (𝓝 B₀)
  massTip : Tendsto mass (𝓝[>]R) (𝓝 U₀)

def realClosed {r₀ : ℝ} (v : ℝ→ℝ) (a : Tendsto v (𝓝[>]R) (𝓝 r₀)) (c : ∀r,R<r → ContinuousAt v r) :
    SlabPath R b :=closedPath r₀ (fun t=>(v t:ℂ)) ((Complex.continuous_ofReal.tendsto r₀).comp a)
      (fun r e=>Complex.continuous_ofReal.continuousAt.comp (c r e))

theorem realClosed_tip {rb : R≤b} {r₀ : ℝ} {f : ℝ→ℝ} (a : Tendsto f (𝓝[>]R) (𝓝 r₀)) (c : ∀r,R<r → ContinuousAt f r) :
    realClosed f a c (horizonPoint rb)=(r₀:ℂ) :=by simp [realClosed,closedPath,closeAtTip,horizonPoint]

theorem realClosed_out {r₀ : ℝ} {f : ℝ→ℝ} (a : Tendsto f (𝓝[>]R) (𝓝 r₀)) (c : ∀r,R<r → ContinuousAt f r)
    (x : Icc R b) (e : R<(x:ℝ)) : realClosed f a c x=(f x:ℂ) :=by simp [realClosed,closedPath,closeAtTip,e.ne']

def realRadius (R b : ℝ) : SlabPath R b:=⟨fun t=>(t.val:ℂ),Complex.continuous_ofReal.comp continuous_subtype_val⟩

def canonicalSlab (H : HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p pot mass) (G : HorizonMetric R b k d s) : SlabChart R b where
  radius:=realRadius R b
  invRadius:=inverseRadius H.radius b
  lapse:=realClosed d H.lapseTip H.lapseCont
  speed:=G.speed
  redshift:=G.speedPrime+G.speed*G.densitySlope
  profile:=realClosed p H.scalarTip H.profileCont
  potentialSlope:=realClosed pot H.potentialTip H.slopeCont
  mass:=realClosed mass H.massTip H.massCont
  metricMix:=(realRadius R b)^2*realClosed p H.scalarTip H.profileCont*G.densitySlope-
    (realRadius R b)^2*realClosed (deriv p) H.scalarNormal H.secondCont-2*realRadius R b*realClosed p H.scalarTip H.profileCont

theorem true_exterior_coefficients (H : HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p pot mass) (G : HorizonMetric R b k d s)
    (x : Icc R b) (e : R<(x:ℝ)) :
    let C:=canonicalSlab H G
    C.radius x=(x.val:ℂ) ∧ C.invRadius x=(x.val:ℂ)⁻¹ ∧ C.lapse x=(d x:ℂ) ∧ C.speed x=(s x:ℂ) ∧
    C.redshift x=((deriv s x+s x*(deriv d x/d x):ℝ):ℂ) ∧ C.profile x=(p x:ℂ) ∧
    C.potentialSlope x=(pot x:ℂ) ∧ C.mass x=(mass x:ℂ) ∧
    C.metricMix x=((x.val^2*p x*(deriv d x/d x)-x.val^2*deriv p x-2*x.val*p x:ℝ):ℂ) := by
  obtain ⟨s',r',d',_⟩:=G.exterior x e
  dsimp [canonicalSlab,realRadius,inverseRadius]
  simp only [realClosed_out _ _ x e,s',r',d',Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_ofNat,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    ContinuousMap.sub_apply,ContinuousMap.pow_apply,true_and] <;> rfl

theorem from_true_horizon_limits (H : HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p pot mass) (rb : R<b)
    {γ lam : ℝ} (lp : 0<lam) {z₀ : ℂ} (hz : 0≤z₀.re) :
    ∃ G : HorizonMetric R b k d s,∃t,∃rt : R<t,∃tb : t≤b,∀C V : ℂ,∃ S : ℂ→Seed R t,
      AnalyticSeedAt S z₀ ∧ ∀ᶠ z in 𝓝 z₀,SeedODE rt (restrictChart tb (canonicalSlab H G)) d s k γ lam z C V (S z) ∧
        ∀T,SeedODE rt (restrictChart tb (canonicalSlab H G)) d s k γ lam z C V T → T=S z := by
  obtain ⟨G⟩:=HorizonMetric.of_geometric_limits H.radius H.gravity rb H.speed H.lapse H.speedCont H.firstCont H.lapseCont H.lapseFirst
    H.speedRatio H.normalSpeed H.density
  refine ⟨G,unique_physical_spectral_seed G (canonicalSlab H G) lp H.lapseTipPos hz rfl
    (realClosed_tip H.lapseTip H.lapseCont) G.speedTip ?_⟩
  change G.speedPrime _+G.speed _*G.densitySlope _=(k:ℂ)
  unfold horizonPoint;rw [G.primeTip,G.speedTip,zero_mul,add_zero]

#print axioms true_exterior_coefficients
#print axioms from_true_horizon_limits
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
