import AdS4CFT3.ThermalHairPolarDynamicUVRenormalizedEnergy

/-!
# The complete frequency-shifted and BF-renormalized UV energy

Both diagonal BF completion terms and the off-diagonal dynamical
frequency shift are included. The actual metric and BF Dirichlet traces
give vanishing total quadratic boundary energy, even with nonzero
normalizable scalar response. No normalizable response coefficient is
silently set to zero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex ComplexConjugate Filter
open scoped Topology

def fullUVScalarPair (r d s Z p b γ lam z:ℂ) (u:Quad):ℂ:=
  conj u.grav*(gravMomentum r d s Z p b γ lam z u+
    bfGravShift r d s Z lam*u.grav+z^2*(freqDiagonal r d s Z p γ lam*u.grav-
    freqCross r d s Z p γ lam*u.scalar))+
  conj u.scalar*(scalarMomentum r d s Z p b γ lam u+3*γ*r*s*u.scalar-
    z^2*freqCross r d s Z p γ lam*u.grav)

theorem uv_frequency_cross_products {d s Z p log weight:ℝ→ℂ} (G:MetricInfinity d s Z p)
    (L:BoundaryWeight log weight) {γ lam z h j β:ℂ} (ln:lam+2≠0) (zn:z≠0)
    {w:ℝ→Cell} (M:MetricTrace z w 0 h j) (BF:BFPacket log weight s w 0 β):
    let u:=fun r:ℝ=>read r (s r) (p r) z (w r)
    Tendsto (fun r:ℝ=>conj (u r).grav*freqDiagonal r (d r) (s r) (Z r) (p r) γ lam*(u r).grav)
      atTop (𝓝 0) ∧
    Tendsto (fun r:ℝ=>conj (u r).grav*freqCross r (d r) (s r) (Z r) (p r) γ lam*(u r).scalar)
      atTop (𝓝 0) ∧
    Tendsto (fun r:ℝ=>conj (u r).scalar*freqCross r (d r) (s r) (Z r) (p r) γ lam*(u r).grav)
      atTop (𝓝 0):=by
  dsimp only
  let u:=fun r:ℝ=>read r (s r) (p r) z (w r)
  have X:=uv_grav_coordinate G zn M
  obtain ⟨A,W⟩:=uv_scalar_coordinate G L M BF
  obtain ⟨C,D⟩:=uv_frequency_shift_limits (γ:=γ) G ln
  have Xc:Tendsto (fun r:ℝ=>conj (u r).grav) atTop (𝓝 (conj (-h/2-j/(2*z)))):=
    Complex.continuous_conj.continuousAt.tendsto.comp X
  have Wc:Tendsto (fun r:ℝ=>(r:ℂ)*conj (u r).scalar) atTop (𝓝 0):=by
    simpa [Function.comp_def,u] using Complex.continuous_conj.continuousAt.tendsto.comp W
  refine ⟨?_,?_,?_⟩
  · simpa using (Xc.mul D).mul X
  · apply (show Tendsto (fun r:ℝ=>conj (u r).grav*
        (freqCross r (d r) (s r) (Z r) (p r) γ lam/(r:ℂ))*((r:ℂ)*(u r).scalar))
        atTop (𝓝 0) by simpa [u] using (Xc.mul C).mul W).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn
    field_simp [Complex.ofReal_ne_zero.mpr rn];dsimp only [u];ring
  · apply (show Tendsto (fun r:ℝ=>((r:ℂ)*conj (u r).scalar)*
        (freqCross r (d r) (s r) (Z r) (p r) γ lam/(r:ℂ))*(u r).grav)
        atTop (𝓝 0) by simpa [u] using (Wc.mul C).mul X).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn
    field_simp [Complex.ofReal_ne_zero.mpr rn];dsimp only [u];ring

theorem actual_full_uv_pair_zero {d s Z p b log weight:ℝ→ℂ} (G:MetricInfinity d s Z p)
    (L:BoundaryWeight log weight) {γ lam z h j β:ℂ} (ln:lam+2≠0) (zn:z≠0)
    {w:ℝ→Cell} (M:MetricTrace z w 0 h j) (BF:BFPacket log weight s w 0 β)
    (sn:∀ᶠ r in atTop,s r≠0) (B:Tendsto (fun r:ℝ=>(r:ℂ)*b r) atTop (𝓝 0)):
    Tendsto (fun r:ℝ=>fullUVScalarPair r (d r) (s r) (Z r) (p r) (b r) γ lam z
      (read r (s r) (p r) z (w r))) atTop (𝓝 0):=by
  have G0:=uv_renormalized_geometric_pair (γ:=γ) G L ln zn M BF sn B
  have S0:=uv_scalar_renormalized_pair (γ:=γ) G L ln M BF sn B
  obtain ⟨D,C,E⟩:=uv_frequency_cross_products (γ:=γ) G L ln zn M BF
  have J:=
    (G0.add S0).add (((D.sub C).sub E).const_mul (z^2))
  let u:=fun r:ℝ=>read r (s r) (p r) z (w r)
  apply (show Tendsto (fun r:ℝ=>conj (u r).grav*(gravMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam z (u r)+
      bfGravShift r (d r) (s r) (Z r) lam*(u r).grav)+
      conj (u r).scalar*(scalarMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam (u r)+3*γ*(r:ℂ)*s r*(u r).scalar)+
      z^2*(conj (u r).grav*freqDiagonal r (d r) (s r) (Z r) (p r) γ lam*(u r).grav-
        conj (u r).grav*freqCross r (d r) (s r) (Z r) (p r) γ lam*(u r).scalar-
        conj (u r).scalar*freqCross r (d r) (s r) (Z r) (p r) γ lam*(u r).grav)) atTop (𝓝 0)
      by simpa [u] using J).congr'
  filter_upwards with r
  dsimp [fullUVScalarPair,u];ring

#print axioms actual_full_uv_pair_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
