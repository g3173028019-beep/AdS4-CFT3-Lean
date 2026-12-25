import AdS4CFT3.HydroElectricRNDyonicDimensionfulChargeLocus
/-! # Uniform energy-density pole-skipping at the dimensional Hawking point throughout an open dyonic charge annulus. -/
noncomputable section
open Set Complex Real Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
open ChargeVariation Longitudinal.MagneticCrossing
open RN.Lab (chargeParameter angularCos angularSin hawking dimensionful dimensionless physicalStar scaling)

lemma dimensionful_form {F:Param→Param} {p:Param} (G:Normal F p) {h:ℝ} (hp:0<h):
    Nonempty (Normal (F ∘ dimensionless h) (dimensionful h p)):=by
  have d(q:Param):AnalyticAt ℂ (dimensionless h) q:=analyticAt_fst.div_const.prod analyticAt_snd.div_const
  have u(q:Param):AnalyticAt ℂ (dimensionful h) q:=
    (analyticAt_const.fun_mul analyticAt_fst).prod (analyticAt_const.fun_mul analyticAt_snd)
  have pp:dimensionless h (dimensionful h p)=p:=(scaling hp p).2
  have L:Tendsto (dimensionless h) (𝓝 (dimensionful h p)) (𝓝 p):=by
    simpa only [pp] using (d (dimensionful h p)).continuousAt.tendsto
  refine ⟨⟨dimensionful h ∘ G.inverse,?_,?_,(pp ▸ G.analytic).comp (d _),
    (u _).comp G.inverseAnalytic,?_,?_⟩⟩
  · change F (dimensionless h (dimensionful h p))=0;rw [pp,G.central]
  · change dimensionful h (G.inverse 0)=_;rw [G.base]
  · filter_upwards [L.eventually G.leftInv] with q a
    change dimensionful h (G.inverse (F (dimensionless h q)))=q;rw [a,(scaling hp q).1]
  · filter_upwards [G.rightInv] with y a
    change F (dimensionless h (dimensionful h (G.inverse y)))=y;rw [(scaling hp _).2,a]

/-- Nonempty dimensionless interval around 3/5, not merely generic
directions in the charge plane or an argument at a discrete radius. -/
theorem physical_annulus:
    ∀ᶠa in 𝓝 (3/5:ℝ),∀ h n b:ℝ,0<h→chargeParameter h n b=a→
      Nonempty (Normal (measuredDyonic h n b) (physicalStar h n b)):=by
  have V:ContinuousAt normalizedCharge (3/5:ℝ):=Complex.continuous_ofReal.continuousAt.sub continuousAt_const
  have at0:normalizedCharge (3/5:ℝ)=0:=by norm_num [normalizedCharge,a0]
  have L:Tendsto normalizedCharge (𝓝 (3/5:ℝ)) (𝓝 (0:ℂ)):=by rw [←at0];exact V.tendsto
  filter_upwards [L.eventually (uniform_fourier 1 (by norm_num)),eventually_gt_nhds (a:=(3/5:ℝ)) (b:=0) (by norm_num)] with a band ap
  intro h n b hp eq
  have orient:=(physical_orientation hp (eq ▸ ap)).2.2
  obtain ⟨g⟩:=band _ orient
  have dy:=dimensionful_form g hp
  unfold measuredDyonic;rw [←chaos_physical hp n b,eq];exact dy

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
