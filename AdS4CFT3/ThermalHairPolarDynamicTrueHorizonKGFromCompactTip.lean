import AdS4CFT3.ThermalHairPolarDynamicAllPositiveHarmonicBackground

/-!
# The real nonextremal KG tip relation from the true compactified background

The physical finite-hair exterior already contains the
nonextremal compactified horizon's exact cancellation
d Q = P E rho. Taking actual background limits of the
physical coordinates gives Q=R b_H, P=R² p_H,
E=R k and rho=R⁻², with d=d_H. The original KG relation
k p_H=d_H b_H is therefore a consequence of those
verified geometric end conditions, not an extra assumption
in the real-frequency absorption proof.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Frequency UVScale
open scoped Topology

theorem actual_real_horizon_KG_from_compact_tip {P:PhysicalWeylProblem}
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (B:WeylBackground P):k*p₀=d₀*B₀:=by
  obtain ⟨x,L,ND,F,KG⟩:=B.exterior.tip
  obtain ⟨sl,zl⟩:=actual_horizon_real_speed_redshift_limits T B.geom
  have rd:Tendsto (fun r:ℝ=>r) (𝓝[>]P.R) (𝓝 P.R):=nhdsWithin_le_nhds
  have d0:x 0=d₀:=tendsto_nhds_unique (tendsto_pi_nhds.mp L 0) T.lapseTip
  have L0:Tendsto (fun r=>r*P.Z r-2*P.s r+P.lam*P.d r)
      (𝓝[>]P.R) (𝓝 (P.R*k+P.lam*d₀)):=by
    simpa only [mul_zero,sub_zero] using ((rd.mul zl).sub (sl.const_mul 2)).add (T.lapseTip.const_mul P.lam)
  have l0:x 2=P.R*k+P.lam*d₀:=tendsto_nhds_unique (tendsto_pi_nhds.mp L 2) L0
  have p0:x 3=P.R^2*p₀:=tendsto_nhds_unique (tendsto_pi_nhds.mp L 3) ((rd.pow 2).mul T.scalarTip)
  have b0:x 4=P.R*B₀:=tendsto_nhds_unique (tendsto_pi_nhds.mp L 4) (rd.mul T.potentialTip)
  have r0:x 5=(P.R⁻¹)^2:=tendsto_nhds_unique (tendsto_pi_nhds.mp L 5) ((rd.inv₀ T.radius.ne').pow 2)
  change x 0*x 4=x 3*(x 2-x 0*P.lam)*x 5 at KG
  rw [d0,b0,p0,l0,r0] at KG
  have E:P.R^2*p₀*(P.R*k+P.lam*d₀-d₀*P.lam)*(P.R⁻¹)^2=P.R*k*p₀:=by
    field_simp [T.radius.ne'] <;> ring
  rw [E] at KG
  apply mul_left_cancel₀ T.radius.ne'
  linear_combination -KG

#print axioms actual_real_horizon_KG_from_compact_tip
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
