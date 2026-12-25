import AdS4CFT3.ThermalHairHomogeneousActualStaticReconstruction

/-!
# Static conserved-charge blackening formula at the simple horizon

The algebraic reconstruction
δF=−2γ r F p v−2J/(rD)
has a finite one-sided limit when F→0, radius and lapse
stay nonzero, and the scalar and background gradient are
regular. Only the J term remains. This small endpoint
lemma is independent of the particular physical source
chart and avoids any singular moving-horizon gauge limit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

theorem static_charge_blackening_tip_limit
    {R:ℝ} {γ J dH pH a:ℂ} (Rn:(R:ℂ)≠0) (dn:dH≠0)
    {d s p v:ℝ→ℂ}
    (D:Tendsto d (𝓝[>]R) (𝓝 dH))
    (S:Tendsto s (𝓝[>]R) (𝓝 0))
    (P:Tendsto p (𝓝[>]R) (𝓝 pH))
    (V:Tendsto v (𝓝[>]R) (𝓝 a)):
    Tendsto (staticArealBlackRebuild γ J d s p v) (𝓝[>]R) (𝓝 (-2*J/((R:ℂ)*dH))) :=by
  have I:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp nhdsWithin_le_nhds
  have F:Tendsto (s/d) (𝓝[>]R) (𝓝 0):=by
    simpa only [zero_div] using S.div D dn
  have L:=(((I.const_mul (-2*γ)).mul F).mul P).mul V
  simp only [mul_zero,zero_mul] at L
  have c:Tendsto (fun _:ℝ=>2*J) (𝓝[>]R) (𝓝 (2*J)):=tendsto_const_nhds
  have right:=c.div (I.mul D) (mul_ne_zero Rn dn)
  have H:=L.sub right
  simp only [zero_sub] at H
  rw [show -(2*J/((R:ℂ)*dH)) = -2*J/((R:ℂ)*dH) by ring] at H
  refine H.congr' ?_
  filter_upwards with r
  rfl

#print axioms static_charge_blackening_tip_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous
