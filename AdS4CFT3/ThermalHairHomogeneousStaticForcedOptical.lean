import AdS4CFT3.ThermalHairHomogeneousActualStaticForcedSolution

/-!
# True optical pair for the independent static thermal-charge mode

For ψ=r v and η=S(r v)', the actual static forced master
reduces exactly to ψ'=η/S and
    η'=U_hom ψ/S+Q/r.
The extra source is Q=2J(r p)' from the original conserved
metric integration charge. The homogeneous potential is
the same actual finite-hair Einstein-backreacted potential;
this is not a new probe model and is not obtained by taking
a singular positive-angular-momentum limit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

structure ForcedRealOpticalRows (R:ℝ) (s U:ℝ→ℝ) (Q ψ η:ℝ→ℂ):Prop where
  field : ∀r>R,HasDerivAt ψ (η r/(s r:ℂ)) r
  normal : ∀r>R,HasDerivAt η ((U r:ℂ)/(s r:ℂ)*ψ r+Q r/(r:ℂ)) r

theorem actual_static_forced_optical_rows {P:PhysicalWeylProblem}
    (B:WeylBackground P) {a J:ℂ} {v:ℝ→ℂ} (H:ActualStaticForcedSolution P a J v):
    ForcedRealOpticalRows P.R P.s (actualHomogeneousPotential P) (actualStaticThermalLoad P J)
      (masterField v) (masterOpticalNormal (realLift P.s) v (deriv v)):=by
  let G:=actual_homogeneous_background B
  constructor
  · intro r hr
    have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
    apply (I.fun_mul (H.field r hr).hasDerivAt).congr_deriv
    unfold masterOpticalNormal scalarMomentum realLift
    have sn:(P.s r:ℂ)≠0:=B.geom.nonzeroSpeed r hr
    field_simp [sn,Complex.ofReal_ne_zero.mpr (B.geom.radius.trans hr).ne'] <;> ring
  · intro r hr
    have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
    have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (B.geom.radius.trans hr).ne'
    have sn:(P.s r:ℂ)≠0:=B.geom.nonzeroSpeed r hr
    have E:=(((G.speedDiff r hr).hasDerivAt).fun_mul (H.field r hr).hasDerivAt).fun_add
      ((H.master r hr).div I rn)
    apply E.congr_deriv
    rw [actual_static_thermal_source_readout B J hr,←actual_homogeneous_potential_readout B hr]
    unfold effectivePotential masterLoad scalarMomentum masterField
    simp only [realLift,zero_pow (by norm_num:2≠0),zero_mul,zero_add]
    field_simp [rn,sn] <;> ring

theorem actual_static_forced_optical_horizon_trace
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J:ℂ} {v:ℝ→ℂ} (H:ActualStaticForcedSolution P a J v)
    {uH:ℂ} (u:Tendsto (deriv v) (𝓝[>]P.R) (𝓝 uH)):
    Tendsto (masterField v) (𝓝[>]P.R) (𝓝 ((P.R:ℂ)*a))∧
      Tendsto (masterOpticalNormal (realLift P.s) v (deriv v)) (𝓝[>]P.R) (𝓝 0):=by
  have r:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]P.R) (𝓝 (P.R:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp nhdsWithin_le_nhds
  have v0:Tendsto v (𝓝[>]P.R) (𝓝 a):=H.volterra.horizon ▸ H.volterra.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have I:Tendsto (fun r:ℝ=>r) (𝓝[>]P.R) (𝓝 P.R):=nhdsWithin_le_nhds
  have sr:Tendsto P.s (𝓝[>]P.R) (𝓝 0):=by
    apply (show Tendsto (fun r:ℝ=>P.s r/(r-P.R)*(r-P.R)) (𝓝[>]P.R) (𝓝 0)
      by simpa only [sub_self,mul_zero] using T.speedRatio.mul (I.sub_const P.R)).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    field_simp [(sub_pos.mpr (show P.R<r from hr)).ne']
  have s:Tendsto (realLift P.s) (𝓝[>]P.R) (𝓝 0):=by
    change Tendsto (fun r:ℝ=>(P.s r:ℂ)) _ _
    simpa only [Function.comp_def,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp sr
  refine ⟨r.mul v0,?_⟩
  unfold masterOpticalNormal scalarMomentum
  have rn:(P.R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr T.radius.ne'
  simpa only [zero_mul,mul_zero,zero_div,add_zero,Function.comp_def,Pi.div_apply] using
    (s.mul v0).add (((r.pow 2).mul s).mul u |>.div r rn)

#print axioms actual_static_forced_optical_rows
#print axioms actual_static_forced_optical_horizon_trace
end AdS4CFT3.Scalar.Thermal.Homogeneous
