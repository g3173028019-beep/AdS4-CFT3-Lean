import AdS4CFT3.ThermalHairPolarStaticPhysicalDeformation
import AdS4CFT3.ThermalHairPolarStaticActualEndTraces

/-!
# The deformed canonical flux has the correct physical Dirichlet endpoints

For the chosen metric and BF shifts, the finite counterterm-subtracted
quadratic flux has zero limit at any regular nonextremal horizon and at
the AdS boundary when its ordinary metric and logarithmic scalar sources
vanish. The BF matter contribution is expressed by the strong normal
coefficient, not the divergent unshifted product φ Π.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Set Filter Complex
open scoped Topology ComplexConjugate

def renPair (r d s Z p b γ lam : ℂ) (u : State) :=
  areaCoeff d s Z lam*conj u.lapse*(u.area-u.lapse/2)+
    metricMatterCoeff r d s Z p b γ*conj u.lapse*u.matter+
    metricNormalCoeff s Z p γ*conj u.lapse*u.normal+
    2*γ*conj u.matter*(u.normal+(3/2)*r*s*u.matter)

def renCurve (d s Z p b : ℝ→ℂ) (γ lam : ℂ) (u : ℝ→State) (r : ℝ) :=
  renPair r (d r) (s r) (Z r) (p r) (b r) γ lam (u r)

theorem conjugateTendsto {ι : Type*} {f : Filter ι} {x : ι→ℂ} {v : ℂ}
    (h : Tendsto x f (𝓝 v)) : Tendsto (fun r=>conj (x r)) f (𝓝 (conj v)):=
  Complex.continuous_conj.continuousAt.tendsto.comp h

theorem ren_horizon_zero {R : ℝ} (rp : 0<R) {d s Z p b : ℝ→ℂ} {D k P B : ℂ}
    (G : Horizon R d s Z p b D k P B) {u : ℝ→State} {C V : ℂ} (U : Tip R u C V) (γ lam : ℂ) :
    Tendsto (renCurve d s Z p b γ lam u) (𝓝[>]R) (𝓝 0):=by
  have t:Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=
    continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have rn:(R:ℂ)≠0:=ofReal_ne_zero.mpr rp.ne'
  have A:Tendsto (fun r=>areaCoeff (d r) (s r) (Z r) lam) (𝓝[>]R) (𝓝 0):=by
    have e:=((G.lapse.mul G.speed).mul_const (lam+2)).div G.redshift G.rank
    change Tendsto (fun r=>d r*s r*(lam+2)/Z r) (𝓝[>]R) (𝓝 (D*0*(lam+2)/k)) at e
    simpa only [areaCoeff,mul_zero,zero_mul,zero_div] using e
  have B':Tendsto (fun r=>metricNormalCoeff (s r) (Z r) (p r) γ) (𝓝[>]R) (𝓝 0):=by
    have e:=((G.speed.mul G.profile).const_mul (2*γ)).div G.redshift G.rank
    change Tendsto (fun r=>2*γ*(s r*p r)/Z r) (𝓝[>]R) (𝓝 (2*γ*(0*P)/k)) at e
    apply (show Tendsto (fun r=>2*γ*(s r*p r)/Z r) (𝓝[>]R) (𝓝 0) by simpa using e).congr'
    filter_upwards with r;dsimp [metricNormalCoeff];ring
  have C':Tendsto (fun r : ℝ=>metricMatterCoeff r (d r) (s r) (Z r) (p r) (b r) γ) (𝓝[>]R) (𝓝 0):=by
    have e:=((((t.pow 2).mul G.speed).const_mul (2*γ)).div G.redshift G.rank).mul
      (((G.profile.mul G.redshift).sub (G.lapse.mul G.force)).add ((((G.speed.mul G.profile).const_mul 2)).div t rn))
    apply (show Tendsto (fun r : ℝ=>2*γ*((r:ℂ)^2*s r)/Z r*(p r*Z r-d r*b r+2*(s r*p r)/r)) (𝓝[>]R) (𝓝 0) by simpa using e).congr'
    filter_upwards with r;dsimp [metricMatterCoeff];ring
  have R₁:=((A.mul (conjugateTendsto U.lapse)).mul (U.area.sub (U.lapse.div_const 2)))
  have R₂:=((C'.mul (conjugateTendsto U.lapse)).mul U.matter)
  have R₃:=((B'.mul (conjugateTendsto U.lapse)).mul U.normal)
  have R₄:=((conjugateTendsto U.matter).const_mul (2*γ)).mul
    (U.normal.add ((((t.mul G.speed).const_mul (3/2:ℂ))).mul U.matter))
  change Tendsto (fun r : ℝ=>renPair r (d r) (s r) (Z r) (p r) (b r) γ lam (u r)) (𝓝[>]R) (𝓝 0)
  simpa [renPair,mul_assoc] using (((R₁.add R₂).add R₃).add R₄)

theorem unscaled_lapse_zero {u : ℝ→State} {m h : ℂ} (G : MetricUV u m h):
    Tendsto (fun r=>(u r).lapse) atTop (𝓝 0):=by
  have inv:Tendsto (fun r : ℝ=>(r:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa [Function.comp_def,Complex.ofReal_inv] using Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ=>r⁻¹) atTop (𝓝 0))
  apply (show Tendsto (fun r : ℝ=>(r:ℂ)*(u r).lapse*(r:ℂ)⁻¹) atTop (𝓝 0) by simpa using G.lapse.mul inv).congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with r h;field_simp [ofReal_ne_zero.mpr h]

theorem scalar_renormalized_limit {d s Z p b L W : ℝ→ℂ} (G : Falloff d s Z p b) (S : LogScale L W)
    (realWeight : ∀ᶠ r in atTop,conj (W r)=W r) {u : ℝ→State} {β : ℂ} (U : BFTrace L W s u 0 β) :
    Tendsto (fun r : ℝ=>conj (u r).matter*((u r).normal+(3/2)*(r:ℂ)*s r*(u r).matter)) atTop (𝓝 0):=by
  have X:Tendsto (scalarX W u) atTop (𝓝 β):=by simpa only [mul_zero,sub_zero] using U.finite
  have N:=U.normal_finite S
  have z :=(G.speed.mul ((conjugateTendsto X).mul N))
  apply (show Tendsto (fun r : ℝ=>s r/(r:ℂ)^2*(conj (scalarX W u r)*scalarN W s u r)) atTop (𝓝 0) by simpa using z).congr'
  have nz:∀ᶠ r in atTop,s r/(r:ℂ)^2≠0:=G.speed.eventually_ne one_ne_zero
  filter_upwards [uv_nondegenerate G,nz,S.squared,realWeight] with r ⟨rn,_⟩ nz sq real
  have sn:s r≠0:=fun h=>nz (by simp [h])
  dsimp [scalarX,scalarN];rw [map_mul,real]
  field_simp [rn,sn] <;> rw [←sq] <;> ring

#print axioms ren_horizon_zero
#print axioms scalar_renormalized_limit
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
