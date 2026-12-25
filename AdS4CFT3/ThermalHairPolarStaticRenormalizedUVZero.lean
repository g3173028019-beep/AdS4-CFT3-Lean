import AdS4CFT3.ThermalHairPolarStaticRenormalizedEnergyEnds

/-!
# Source-free static BF Dirichlet data have zero renormalized energy flux

The UV metric cross terms are estimated using exactly the actual compact
AdS redshift and scalar falloff. No finite normalizable amplitude is
set to zero. The scalar boundary term is the already derived strongly
renormalized BF product. The resulting zero flux completes the endpoint
part of a positive-energy exclusion argument for the true coupled static
boundary-value problem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Complex Set Filter
open scoped Topology ComplexConjugate

theorem metric_ren_end {d s Z p b : ℝ→ℂ} (G : Falloff d s Z p b)
    {u : ℝ→State} {h : ℂ} (U : MetricUV u 0 h) (lam : ℂ):
    Tendsto (fun r=>areaCoeff (d r) (s r) (Z r) lam*conj (u r).lapse*((u r).area-(u r).lapse/2)) atTop (𝓝 0):=by
  have a:=((G.lapse.mul G.speed).mul_const (lam+2)).div G.redshift (by norm_num : (2:ℂ)≠0)
  have H:=U.size.sub ((unscaled_lapse_zero U).div_const 2)
  have q:=(a.mul (conjugateTendsto U.lapse)).mul H
  apply (show Tendsto (fun r : ℝ=>d r*(s r/(r:ℂ)^2)*(lam+2)/(Z r/(r:ℂ))*conj ((r:ℂ)*(u r).lapse)*
      ((u r).area-(u r).lapse/2)) atTop (𝓝 0) by simpa using q).congr'
  filter_upwards [uv_nondegenerate G] with r ⟨rn,zn⟩
  dsimp [areaCoeff];rw [map_mul,conj_ofReal];field_simp [rn,zn] <;> ring

theorem matter_cross_end {d s Z p b : ℝ→ℂ} (G : Falloff d s Z p b)
    {u : ℝ→State} {m h : ℂ} (U : MetricUV u m h) (γ : ℂ):
    Tendsto (fun r : ℝ=>metricMatterCoeff r (d r) (s r) (Z r) (p r) (b r) γ*conj (u r).lapse*(u r).matter) atTop (𝓝 0):=by
  have a:=(G.speed.const_mul (2*γ)).div G.redshift (by norm_num : (2:ℂ)≠0)
  have b':=(G.gradient.mul G.redshift).sub (G.lapse.mul G.force)
  have c':=(G.speed.mul G.gradient).const_mul 2
  have e:=(((a.mul (b'.add c')).mul (conjugateTendsto U.lapse)).mul U.matter)
  apply (show Tendsto (fun r : ℝ=>2*γ*(s r/(r:ℂ)^2)/(Z r/(r:ℂ))*
    (((r:ℂ)^2*p r)*(Z r/(r:ℂ))-d r*((r:ℂ)*b r)+2*((s r/(r:ℂ)^2)*((r:ℂ)^2*p r)))*
      conj ((r:ℂ)*(u r).lapse)*((r:ℂ)*(u r).matter)) atTop (𝓝 0) by simpa using e).congr'
  filter_upwards [uv_nondegenerate G] with r ⟨rn,zn⟩
  dsimp [metricMatterCoeff];rw [map_mul,conj_ofReal];field_simp [rn,zn] <;> ring

theorem normal_cross_end {d s Z p b : ℝ→ℂ} (G : Falloff d s Z p b)
    {u : ℝ→State} {m h : ℂ} (U : MetricUV u m h) (γ : ℂ):
    Tendsto (fun r=>metricNormalCoeff (s r) (Z r) (p r) γ*conj (u r).lapse*(u r).normal) atTop (𝓝 0):=by
  have a:=((G.speed.mul G.gradient).const_mul (2*γ)).div G.redshift (by norm_num : (2:ℂ)≠0)
  have e:=(a.mul (conjugateTendsto U.lapse)).mul U.normal
  apply (show Tendsto (fun r : ℝ=>2*γ*(s r/(r:ℂ)^2*((r:ℂ)^2*p r))/(Z r/(r:ℂ))*
    conj ((r:ℂ)*(u r).lapse)*((u r).normal/(r:ℂ)^2)) atTop (𝓝 0) by simpa using e).congr'
  filter_upwards [uv_nondegenerate G] with r ⟨rn,zn⟩
  dsimp [metricNormalCoeff];rw [map_mul,conj_ofReal];field_simp [rn,zn] <;> ring

theorem renormalized_dirichlet_zero {d s Z p b L W : ℝ→ℂ} (G : Falloff d s Z p b) (S : LogScale L W)
    (realWeight : ∀ᶠ r in atTop,conj (W r)=W r) {u : ℝ→State} {h β : ℂ}
    (U : BFTrace L W s u 0 β) (M : MetricUV u 0 h) (γ lam : ℂ):
    Tendsto (renCurve d s Z p b γ lam u) atTop (𝓝 0):=by
  have j:=(((metric_ren_end G M lam).add (matter_cross_end G M γ)).add (normal_cross_end G M γ)).add
    ((scalar_renormalized_limit G S realWeight U).const_mul (2*γ))
  change Tendsto (fun r : ℝ=>renPair r (d r) (s r) (Z r) (p r) (b r) γ lam (u r)) atTop (𝓝 0)
  simpa [renPair,mul_assoc] using j

#print axioms renormalized_dirichlet_zero
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
